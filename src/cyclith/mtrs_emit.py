"""Emit the native Runtime MTrs interface after certify.render's checked TypedDesign."""

import re
from .rtl_state import state_schema
from .schema import require


def names(prefix, items, used=None):
    # Every stem has a fixed alphabetic prefix, even for escaped identifiers,
    # Rocq keywords, and RTL names that happen to start with a digit.
    if used is None:
        used = set()
    for item in items:
        base = prefix + re.sub('[^a-zA-Z0-9_]', '_', item.name)
        name, index = base, 1
        while name in used:
            index += 1
            name = f'{base}_{index}'
        used.add(name)
        yield name, item


def codec(pin):
    ty = f'bits (Z.pos {pin.width}%positive)'
    value = f'(bitsCodec {pin.width}%positive)'
    for n in reversed(pin.dimensions):
        ty = f'Vector.t ({ty}) {n}%nat'
        value = f'(arrayCodec {n}%nat {value})'
    return ty, value


def sequence(items):
    return '[' + '; '.join(items) + ']'


def record(name, pins, children, ids):
    declarations, zeros, fields, subtrees, reads, proofs = [], [], [], [], [], []
    for label, pin in pins:
        ty, c = codec(pin)
        key = ids[pin.symbol]
        declarations.append(f'{label} : {ty}')
        zeros.append(f'(ValueCodec.zeroValue {c})')
        fields.append(f'({key}, packValue {c} ({label} r))')
        reads.append(f'readField {c} m {key}')
        proofs.append(f'readField_pack {c} (encode{name} r) {key} ({label} r) eq_refl')
    for label, ty, key in children:
        declarations.append(f'{label} : {ty}')
        zeros.append('zero' + ty)
        subtrees.append(f'({key}, encodeState ({label} r))')
        reads.append(f'readChild {ty} m {key}')
        proofs.append(f'readChild_encode (encode{name} r) {key} ({label} r) eq_refl')
    body = '\n  ' + ';\n  '.join(declarations) + '\n' if declarations else ''
    constructor = 'Build_' + name
    decode = 'Some ' + constructor
    if reads:
        variables = [f'x{k}' for k in range(len(reads))]
        decode = 'Some (' + constructor + ' ' + ' '.join(variables) + ')'
        for read_expr, var in reversed(list(zip(reads, variables))):
            decode = f'match {read_expr} with\n  | None => None\n  | Some {var} => {decode}\n  end'
    rewrites = ''.join(f'  rewrite ({p}).\n' for p in proofs)
    return f'''
Record {name} := {{{body}}}.
Definition zero{name} : {name} := {' '.join([constructor, *zeros])}.
Definition encode{name} (r : {name}) : HMap :=
  mkNode {sequence(fields)} {sequence(subtrees)}.
Definition decode{name} (m : HMap) : option {name} :=
  {decode}.
Lemma decode_encode_{name} r : decode{name} (encode{name} r) = Some r.
Proof.
  unfold decode{name}.
{rewrites}  destruct r. reflexivity.
Qed.
#[global] Instance structured{name} : StructuredState {name} :=
  Build_StructuredState {name} decode{name} encode{name} decode_encode_{name}.
'''


def emit_interface(design, *, clock, polarity, reset):
    """Emit nominal state/port records, clock checks, and runtime."""
    root, inputs, outputs, inferred = state_schema(design)

    def control(pins, name, flag):
        matches = [p for p in pins if p.name == name]
        require(len(matches) == 1 and matches[0].width == 1 and not matches[0].dimensions,
                f'{flag} must name a one-bit top-level data input')
        return matches[0]

    clock_id = control(inputs, clock, '--clock').symbol if clock is not None else None
    edge = polarity.capitalize() if polarity else None
    if inferred:
        clock_id = inferred[0] if clock_id is None else clock_id
        edge = edge or inferred[1]
        require((clock_id, edge) == inferred, 'clock or polarity disagrees with the edge demand')
    require(clock_id is not None or edge is None, 'polarity without a clock')
    edge = edge or 'Rising'
    data = [p for p in inputs if p.symbol != clock_id]
    rst = control(data, reset, '--reset') if reset is not None else None

    ids, instances, records = {}, [], []
    used = set()
    definitions = ['\nRequire Export Cyclith.Runtime.Runtime.',
                   'Module Ids.']

    def symbols(fields):
        for label, pin in fields:
            ids[pin.symbol] = 'Ids.' + label
            definitions.append(f'  Definition {label} : SymbolId := SymId {pin.symbol}%N.')

    symbols(names('port_', inputs + outputs, used))

    def tree(node):
        suffix = '' if node is root else f'{node.instance}_'
        ty = 'Flops' if node is root else f'Flops_{node.instance}'
        fields = list(names('reg_' + suffix, node.flops, used))
        symbols((label, pin) for label, pin in fields if pin.symbol not in ids)
        children = []
        for label, sub in names('child_' + suffix, node.children, used):
            key = 'Ids.' + label
            instances.append(key)
            definitions.append(f'  Definition {label} : InstanceId := InstId {sub.instance}%N.')
            children.append((label, tree(sub), key))
        records.append(record(ty, fields, children, ids))
        return ty

    tree(root)
    definitions.append('End Ids.\n')
    records.insert(0, record('Inputs', names('in_', data), [], ids))
    out_fields = list(names('out_', outputs))
    records.append(record('Outputs', out_fields, [], ids))
    text = '\n'.join(definitions) + ''.join(records)
    clock_term = '[]'
    if clock_id is not None:
        root_id = ids[clock_id]
        clock_term = f'clockSet imported_design {edge} {root_id}'
        text += f'''
Lemma selected_clock : checkCycleClocksAt imported_design {root_id} {edge}
    ({clock_term}) = true.
Proof. vm_compute. reflexivity. Qed.
'''
    text += f'''
Definition clocks : list SymbolId := {clock_term}.
Lemma clocks_ok : CycleClocks imported_design clocks.
Proof. apply checkCycleClocks_sound; vm_compute; reflexivity. Qed.

Definition runtime_with (imports : CycleImports) : ConcreteCycleRuntime :=
  Build_ConcreteCycleRuntime imported_design imported_design_valid clocks clocks_ok imports.
Definition runtime := runtime_with (fun _ => None).
Definition design_index := indexDesign imported_design.
Lemma inputs_ok : succeeded (concreteInputs runtime) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma outputs_ok : succeeded (concreteOutputs runtime) = true.
Proof. vm_compute. reflexivity. Qed.
Definition inputPorts := checkedValue (concreteInputs runtime) inputs_ok.
Definition outputPorts := checkedValue (concreteOutputs runtime) outputs_ok.
Lemma ports_ok : concreteInputs runtime = Done inputPorts /\\
                 concreteOutputs runtime = Done outputPorts.
Proof. split; apply checkedValue_spec. Qed.
Lemma codec_ports :
  map port_desc_symbol inputPorts = {sequence(ids[p.symbol] for p in data)} /\\
  map port_desc_symbol outputPorts = {sequence(ids[p.symbol] for p in outputs)} /\\
  portsConform inputPorts (encodeState zeroInputs) = true /\\
  portsConform outputPorts (encodeState zeroOutputs) = true.
Proof. vm_compute. repeat split. Qed.
'''
    return text, instances, ids[rst.symbol] if rst else None


def emit_mtrs(design, *, clock, polarity, rounds, height, reset, reset_neg):
    text, instances, reset_id = emit_interface(
        design, clock=clock, polarity=polarity, reset=reset)
    text += f'''
Lemma zeroFlops_fit : PatchFits.FlopsFit imported_design emptyEtrs (rootInstance imported_design)
    (encodeState zeroFlops).
Proof. apply (indexedCheckMaskedNativeState_sound imported_design design_index eq_refl).
  vm_cast_no_check (eq_refl true). Qed.

Definition compiled_cycle : CompiledCycle :=
  compileCycleChecked design_index runtime {rounds}%nat {height}%nat inputPorts outputPorts.

(* An opaque slot stores the callee's keys. Its CheckedBoundary, rather
   than the inline Flops decoder, checks that subtree during initialCycle. *)
Definition mtrs_with (imports : CycleImports) (n height : nat) : MTrs :=
  let c := compileCycleChecked design_index (runtime_with imports) n height inputPorts outputPorts in
  if existsb (fun j => match imports j with Some _ => true | None => false end)
             {sequence(instances)}
  then checkedCompiledMTrs (I:=Inputs) (F:=HMap) c inputPorts outputPorts
  else checkedCompiledMTrs (I:=Inputs) (F:=Flops) c inputPorts outputPorts.
Definition mtrs : MTrs :=
  checkedCompiledMTrs (I:=Inputs) (F:=Flops) compiled_cycle inputPorts outputPorts.
Definition asChild : CycleImport := Build_CycleImport mtrs
  (indexedNativeBoundary imported_design design_index eq_refl).
'''
    if reset_id:
        text += f'''Definition pkg : ModulePkg MTrs :=
  Build_ModulePkg MTrs mtrs {reset_id} {str(reset_neg).lower()}.
'''
    return text.encode('utf-8')
