import json, pathlib, subprocess, sys

cxx, flags, slang_libs = sys.argv[1:4]
root = pathlib.Path(__file__).resolve().parents[2]
out = root / "build/identity.json"
record = {
    "compiler": subprocess.check_output(
        [cxx, "--version"], text=True
    ).splitlines()[0],
    "flags": flags,
    "slang_libs": slang_libs,
}
text = json.dumps(record, sort_keys=True) + "\n"
if not out.exists() or out.read_text() != text:
    out.write_text(text)
