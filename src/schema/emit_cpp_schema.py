"""Generate checked JSON signatures from constructors.json."""
import json
import pathlib
import sys

schema = json.loads(pathlib.Path(__file__).with_name('constructors.json').read_text())
quote = json.dumps
lines = ['// Generated from constructors.json; do not edit.', '#pragma once',
         '#include <map>', '#include <string>', '#include <vector>',
         'namespace cyclith {',
         'struct Signature { std::string result; std::vector<std::string> args, keys; bool record, id; };',
         'inline const std::string syntax_sha256 = ' + quote(schema['syntax_sha256']) + ';',
         'inline const std::map<std::string, Signature> signatures = {']
for name, sig in sorted(schema['constructors'].items()):
    args = sig['args']
    keys = sig.get('fields', sig.get('params', []))
    typed_id = sig['result'].endswith('Id') and args == ['N']
    if len(keys) != len(args) and not typed_id:
        raise ValueError('missing JSON argument names: ' + name)
    vector = lambda xs: '{' + ', '.join(map(quote, xs)) + '}'
    lines.append('  {' + quote(name) + ', {' + quote(sig['result']) + ', ' +
                 vector(args) + ', ' + vector(keys) + ', ' +
                 str('fields' in sig).lower() + ', ' + str(typed_id).lower() + '}},')
lines += ['};', '} // namespace cyclith', '']
out = pathlib.Path(sys.argv[1])
out.parent.mkdir(parents=True, exist_ok=True)
out.write_text('\n'.join(lines))
