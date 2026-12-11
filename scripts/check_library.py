#!/usr/bin/env python3
"""Check module layering and source hygiene; optionally audit the axioms of endpoints.

Read-only. Run from any directory; run `lake build` first when using --axioms.

Layers: Library < Models < {Boolean, Paper} < Tests. A module may import Mathlib and
modules of its own or a lower layer. Paper entries do not depend on the Boolean
development. Sources may not contain `sorry`, `admit`, axiom declarations, or code
replacement attributes.
"""

import argparse
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
PACKAGE = "CoCulture"
IMPORT = re.compile(r"^(?:public\s+)?import\s+(CoCulture(?:\.[A-Za-z0-9_]+)*)\s*$", re.MULTILINE)
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
LAYERS = {
    "Library": {"Library"},
    "Models": {"Library", "Models"},
    "Boolean": {"Library", "Models", "Boolean"},
    "Paper": {"Library", "Models", "Paper"},
    "Tests": None,
}
FORBIDDEN = re.compile(
    r"\bsorry\b|\badmit\b|^\s*(?:private\s+)?axiom\s|@\[(?:extern|implemented_by)\b|\bnative_decide\b",
    re.MULTILINE,
)
COMMENT = re.compile(r"/-.*?-/|--[^\n]*", re.DOTALL)


def sources():
    return [ROOT / f"{PACKAGE}.lean", *sorted((ROOT / PACKAGE).rglob("*.lean"))]


def module_name(path):
    return ".".join(path.relative_to(ROOT).with_suffix("").parts)


def layer(module):
    parts = module.split(".")
    return parts[1] if len(parts) > 2 else None


def module_graph():
    return {module_name(p): set(IMPORT.findall(p.read_text())) for p in sources()}


def check_graph(graph):
    errors = []
    for module, imports in graph.items():
        for dependency in imports:
            if dependency not in graph:
                errors.append(f"{module}: missing import {dependency}")
                continue
            own = layer(module)
            if own is None or LAYERS.get(own) is None:
                continue
            if layer(dependency) not in LAYERS[own]:
                errors.append(f"{module}: layer {own} may not import {dependency}")
    active, finished = set(), set()

    def visit(module):
        if module in active:
            errors.append(f"import cycle through {module}")
            return
        if module in finished:
            return
        active.add(module)
        for dependency in graph.get(module, ()):
            visit(dependency)
        active.remove(module)
        finished.add(module)

    for module in graph:
        visit(module)
    for module in graph:
        if module.count(".") >= 2 and layer(module) not in LAYERS:
            errors.append(f"{module}: not in a known layer")
    return errors


def hygiene_errors():
    errors = []
    for path in sources():
        code = COMMENT.sub("", path.read_text())
        for match in FORBIDDEN.finditer(code):
            errors.append(f"{path.relative_to(ROOT)}: forbidden construct {match.group(0).strip()!r}")
    return errors


def audit_axioms(audit):
    audit = ROOT / audit
    targets = re.findall(r"^#print axioms (\S+)$", audit.read_text(), re.MULTILINE)
    result = subprocess.run(
        ["lake", "env", "lean", str(audit)], cwd=ROOT,
        text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
    )
    if result.returncode:
        return ["Lean axiom audit failed:\n" + result.stdout]
    reports = dict(re.findall(r"^'(.+)' depends on axioms:\s*\[([^\]]*)\]", result.stdout, re.MULTILINE))
    for target in re.findall(r"^'(.+)' does not depend on any axioms", result.stdout, re.MULTILINE):
        reports[target] = ""
    errors = []
    if not targets:
        errors.append(f"{audit.name}: axiom audit has no targets")
    for target in targets:
        if target not in reports:
            errors.append(f"missing axiom report for {target}:\n{result.stdout}")
            continue
        unexpected = {a.strip() for a in reports[target].split(",") if a.strip()} - ALLOWED_AXIOMS
        if unexpected:
            errors.append(f"{target}: unapproved axioms {sorted(unexpected)}")
    if not errors:
        print(f"Axiom audit passed for {len(targets)} endpoints in {audit.relative_to(ROOT)}.")
    return errors


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--axioms", nargs="?", type=Path, const=Path(f"{PACKAGE}/Tests/Axioms.lean"),
                        metavar="FILE", help="audit the endpoints in FILE (default: CoCulture/Tests/Axioms.lean)")
    args = parser.parse_args()
    graph = module_graph()
    errors = check_graph(graph) + hygiene_errors()
    if args.axioms and not errors:
        errors.extend(audit_axioms(args.axioms))
    if errors:
        print("\n".join(errors), file=sys.stderr)
        return 1
    print(f"Layering and source hygiene passed ({len(graph)} modules).")
    return 0


if __name__ == "__main__":
    sys.exit(main())
