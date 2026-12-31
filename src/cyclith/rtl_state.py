"""Derive record fields from Slang's schema-checked, elaborated occurrences."""

from dataclasses import dataclass
from .schema import require


@dataclass(frozen=True)
class Pin:
    name: str
    symbol: int
    width: int
    dimensions: tuple[int, ...]
    mixed: bool = False


@dataclass
class Node:
    name: str
    instance: int
    flops: list[Pin]
    children: list["Node"]


def number(key):
    # read_envelope has already verified the typed ID and its decimal form.
    return int(key.split("(")[1][:-1])


def targets(lvalue):
    """Follow the base, never the index operands, of each written selection."""
    while lvalue["kind"] in ("LSelect", "LMember"):
        lvalue = lvalue["base"]
    if lvalue["kind"] == "LSymbol":
        yield lvalue["symbol"]
    else:
        seq = lvalue["targets"]
        while seq != "LNil":
            yield from targets(seq["head"])
            seq = seq["tail"]


def stores(body):
    if isinstance(body, list):
        for elem in body:
            yield from stores(elem)
    elif isinstance(body, dict):
        if body.get("kind") == "SAssign":
            yield from targets(body["assignment"]["assignment_target"])
        elif body.get("kind") == "SIncDec":
            yield from targets(body["target"])
        else:
            for elem in body.values():
                yield from stores(elem)


def state_schema(d):
    """Return the inline tree, all top pins and the first routed demand.

    Edge-written storage retains its full declared layout, including mixed
    edge/comb symbols. ``Pin.mixed`` records conservative whole-symbol
    ownership, not a lane mask or a canonicality check. Pure edge fields and
    port pins keep their historical shape and default flag.
    """
    instances, ports = d["instance_table"], d["port_table"]
    root, = d["design_roots"]
    edge, comb, links = {}, set(), {}
    demand = None
    for p in d["process_table"].values():
        if p["process_keyword"] in ("AlwaysFF", "AlwaysEdge"):
            edge.setdefault(p["process_owner"], set()).update(stores(p["process_body"]))
            if demand is None and p["process_trigger"]["kind"] == "ExplicitEvents":
                event = p["process_trigger"]["events"][0]
                demand = event["event_symbol"], event["event_edge"]
        else:
            comb.update(stores(p["process_body"]))
    for entry in instances.values():
        for item in entry["instance_items"]:
            if item["kind"] == "ContinuousItem":
                comb.update(targets(item["continuous"]["continuous_target"]))
        for assoc in entry["associations"]:
            pin = ports[assoc["associated_port"]]["port_internal"]
            b = assoc["association_binding"]
            if not isinstance(b, dict):
                continue
            if b["kind"] in ("InputValue", "InputDefault"):
                comb.add(pin)
                if b["kind"] == "InputValue" and b["expr"]["kind"] == "ERead":
                    links[pin] = b["expr"]["symbol"]
            elif b["kind"] == "RoutedClock":
                links[pin] = b["symbol"]
                demand = demand or (pin, b["edge"])
            elif b["kind"] == "OutputValue":
                comb.update(targets(b["target"]))

    def field(name, symbol, ty, mixed=False):
        dims, seen = [], set()
        while True:
            require(ty not in seen, "cyclic RTL type")
            seen.add(ty)
            desc = d["type_table"][ty]["type_desc"]
            if desc["kind"] == "TyAlias":
                ty = desc["target"]
            elif desc["kind"] == "TyUnpackedArray":
                r = desc["bounds"]
                dims.append(abs(r["range_left"] - r["range_right"]) + 1)
                ty = desc["element"]
            else:
                packed = (desc["info"]["atomic_packed"] if desc["kind"] == "TyIntegral"
                          else desc["packed"])
                return Pin(name, number(symbol), packed["packed_width"], tuple(dims), mixed)

    inst_symbols = {}
    for k, s in d["symbol_table"].items():
        owner = s["symbol_owner"]
        if (owner["kind"] == "InstanceOwner" and
                s["symbol_lifetime"] == "StaticLifetime" and
                s["value_role"] in ("MutableVariable", "OutputStorage")):
            inst_symbols.setdefault(owner["instance"], []).append((k, s))

    def node(j):
        e = instances[j]
        written = edge.get(j, set())
        # Static block variables are InstanceOwner storage too: do not filter
        # them by lexical scope (in particular, assignment-style loop indices).
        flops = [field(s["symbol_name"], k, s["symbol_type"], k in comb)
                 for k, s in inst_symbols.get(j, ()) if k in written]
        return Node(e["display_path"].rsplit(".", 1)[-1], number(j), flops,
                    [node(k) for k in e["selected_children"]])

    def top(direction):
        return [field(p["port_name"], p["port_internal"], p["port_type"])
                for p in ports.values() if p["port_owner"] == root and p["port_direction"] == direction]

    if demand:
        k, polarity = demand
        seen = set()
        while k in links:
            require(k not in seen, "cyclic clock route")
            seen.add(k)
            k = links[k]
        demand = number(k), polarity
    return node(root), top("PortInput"), top("PortOutput"), demand
