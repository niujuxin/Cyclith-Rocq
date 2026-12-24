"""Development-only extraction of constructor signatures from the IR sources.
Not an RTL parser. The committed schema is pinned to the exact source digest.
"""

import hashlib, json, pathlib, re

ROOT = pathlib.Path(__file__).resolve().parents[2]
files = sorted((ROOT / "theories/IR").glob("*.v"))
if not files:
    raise ValueError("No IR sources found")
schema = {}
for file in files:
    s = re.sub(r"\(\*.*?\*\)", "", file.read_text(), flags=re.S)
    for m in re.finditer(r"\bRecord\s+(\w+)\s*:=\s*\{(.*?)\}\.", s, re.S):
        name, body = m.groups()
        fields = []
        for f in body.split(";"):
            if f.strip():
                k, v = f.split(":", 1)
                fields.append([k.strip(), v.strip()])
        schema["Build_" + name] = {
            "result": name,
            "args": [v for k, v in fields],
            "fields": [k for k, v in fields],
        }
    for m in re.finditer(r"\bInductive\s+(\w+)\s*:=\s*(.*?)\.", s, re.S):
        first, body = m.groups()
        parts = re.split(r"\bwith\s+(\w+)\s*:=", body)
        groups = [(first, parts[0])] + [
            (parts[i], parts[i + 1]) for i in range(1, len(parts), 2)
        ]
        for typ, b in groups:
            for f in b.split("|"):
                f = f.strip()
                if not f:
                    continue
                # Explicit binders supply JSON names, not record projections.
                if re.match(r"\w+\s*\(", f):
                    name = re.match(r"\w+", f).group()
                    binder = r"\s*\((\w+)\s*:\s*([^()]+)\)"
                    tail = f[len(name):]
                    if not re.fullmatch(f"(?:{binder})+", tail):
                        raise ValueError(f"unsupported constructor binders: {f}")
                    params, args = map(list, zip(*re.findall(binder, tail)))
                    if len(set(params)) != len(params) or "kind" in params:
                        raise ValueError(f"ambiguous JSON parameters: {name}")
                    schema[name] = {"result": typ, "args": args, "params": params}
                    continue
                if ":" in f:
                    name, sig = f.split(":", 1)
                    xs = [x.strip() for x in sig.split("->")]
                    assert xs[-1] == typ, (name, xs, typ)
                    args = xs[:-1]
                else:
                    name = f
                    args = []
                assert re.fullmatch(r"\w+", name.strip()), name
                schema[name.strip()] = {"result": typ, "args": args}
schema.update(
    {"true": {"result": "bool", "args": []}, "false": {"result": "bool", "args": []}}
)
for name, sig in schema.items():
    for arg in sig["args"]:
        if re.search(r"\boption\s+\(*\s*option\b", arg):
            raise ValueError(f"nested option not representable: {name}")

digest = hashlib.sha256(
    b"".join(f.name.encode() + b"\0" + f.read_bytes() for f in files)
).hexdigest()
result = {"syntax_sha256": digest, "constructors": schema}
out = ROOT / "src/schema/constructors.json"
if __name__ == "__main__":
    out.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
