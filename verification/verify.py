#!/usr/bin/env python3
"""Build the Lean proofs and run all project checks.

`fast` checks the paper guide and badges, builds the library and tests with warnings
as errors, audits the axioms of all endpoints, and runs the script tests.
"""
import argparse
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent.parent


def run(args):
    print("+ " + " ".join(map(str, args)), file=sys.stderr, flush=True)
    subprocess.run(list(map(str, args)), check=True, cwd=ROOT)


def fast(_args):
    run([sys.executable, ROOT / "scripts/check_paper_links.py"])
    run(["lake", "--wfail", "build"])
    run([sys.executable, ROOT / "scripts/check_library.py", "--axioms"])
    run([sys.executable, ROOT / "scripts/check_library.py", "--axioms", "CoCulture/Tests/Paper/Audit.lean"])
    run([sys.executable, "-m", "unittest", "discover", "-s", ROOT / "scripts", "-p", "test_*.py"])


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    commands = parser.add_subparsers(dest="command", required=True)
    commands.add_parser("fast", help="build, audit, and check the paper correspondence")
    args = parser.parse_args()
    try:
        {"fast": fast}[args.command](args)
    except (OSError, subprocess.CalledProcessError) as error:
        print(f"Verification failed: {error}", file=sys.stderr)
        return 1
    print("All checks passed.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
