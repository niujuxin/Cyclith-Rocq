"""Readable JSON to data-only Rocq, with optional static certification."""

import argparse
import os
import subprocess
from .schema import DEFAULT_MAX_NODES, check_schema, load, read_envelope
from .certify import check, publish, reject_aliases, render
from .driver import positive_integer


def decode(source, output, certify=False, rocq="rocq", *, max_nodes=DEFAULT_MAX_NODES, **budgets):
    reject_aliases([output], [source])
    check_schema()
    envelope = load(source)
    text = render(read_envelope(envelope, compact_only=True, max_nodes=max_nodes), certify)
    if certify:
        check(envelope["design"], text, rocq, **budgets)
    publish({output: text}, [source])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input")
    parser.add_argument("output")
    parser.add_argument("--certify", action="store_true")
    parser.add_argument("--rocq", default=os.environ.get("ROCQ", "rocq"))
    parser.add_argument("--max-nodes", type=positive_integer, default=DEFAULT_MAX_NODES)
    parser.add_argument("--cpu-seconds", type=positive_integer, default=300)
    parser.add_argument("--timeout", type=positive_integer, default=360)
    parser.add_argument("--memory-mb", type=positive_integer, default=4096)
    args = parser.parse_args()
    try:
        decode(args.input, args.output, args.certify, args.rocq,
               max_nodes=args.max_nodes,
               cpu_seconds=args.cpu_seconds, timeout=args.timeout, memory_mb=args.memory_mb)
    except (OSError, ValueError, TypeError, KeyError, subprocess.SubprocessError, RecursionError) as error:
        parser.exit(1, "decode: " + str(error) + "\n")

if __name__ == "__main__":
    main()
