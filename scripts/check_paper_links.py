#!/usr/bin/env python3
"""Check the paper guide's links, entry and audit coverage, and the paper's Lean badges."""
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parent.parent
ENTRIES = ROOT / "CoCulture/Paper"
AUDIT = ROOT / "CoCulture/Tests/Paper/Audit.lean"
PAPER_TEX = ROOT.parent / "newcontent.tex"
DECLARATION = re.compile(r"^(theorem|def|abbrev)\s+(\w+)", re.MULTILINE)
LINK = re.compile(r"\[([^\]]+)\]\(([^)]+)\)")
DECLARES = r"\b(?:theorem|lemma|def|abbrev|structure|inductive|class|instance|namespace)\s+"


def declares(line, name):
    return re.search(DECLARES + r"(?:\S+\.)?" + re.escape(name) + r"(?=[\s:({\[]|$)", line) is not None


def link_errors(document):
    """Reject missing files, stale line numbers, and mismatched declaration names."""
    errors = []
    for label, url in LINK.findall(document.read_text()):
        if "://" in url or url.startswith("#"):
            continue
        path, _, fragment = url.partition("#")
        target = document.parent / path
        if not target.is_file():
            errors.append(f"{document.name}: missing file {url}")
            continue
        if not fragment:
            continue
        text = target.read_text()
        if fragment.startswith("L") and fragment[1:].isdigit():
            lines = text.splitlines()
            line = int(fragment[1:])
            if not 1 <= line <= len(lines):
                errors.append(f"{document.name}: invalid line {url}")
                continue
            if label.startswith("`") and label.endswith("`"):
                name = label[1:-1].split(".")[-1]
                if not declares(lines[line - 1], name):
                    errors.append(f"{document.name}: {label} is not at {url}")
        elif target.suffix == ".md":
            headings = re.findall(r"^#+ (.+)$", text, re.MULTILINE)
            anchors = {re.sub(r"[^a-z0-9 -]", "", h.lower()).replace(" ", "-") for h in headings}
            if fragment not in anchors:
                errors.append(f"{document.name}: missing heading {url}")
        else:
            errors.append(f"{document.name}: unsupported fragment {url}")
    return errors


def badge_errors(tex):
    """Check \\leanthm{Entry} and \\leandef{File}{Line} badges against the sources."""
    errors = []
    if not tex.is_file():
        return errors
    text = re.sub(r"(?<!\\)%[^\n]*", "", tex.read_text())
    for entry in re.findall(r"\\leanthm\{([^}]+)\}", text):
        if not (ENTRIES / f"{entry}.lean").is_file():
            errors.append(f"{tex.name}: badge for missing entry {entry}")
    for path, line in re.findall(r"\\leandef\{([^}]+)\}\{(\d+)\}", text):
        source = ROOT / "CoCulture" / f"{path}.lean"
        if not source.is_file():
            errors.append(f"{tex.name}: definition badge for missing file {path}")
            continue
        lines = source.read_text().splitlines()
        index = int(line)
        if not 1 <= index <= len(lines) or not re.search(DECLARES + r"\S", lines[index - 1]):
            errors.append(f"{tex.name}: definition badge {path}#L{line} is not at a declaration")
    return errors


def main():
    errors = []
    guides = [ENTRIES / "README.md", ENTRIES / "PROOFS.md"]
    for guide in guides:
        errors.extend(link_errors(guide))
    index, proofs = (p.read_text() for p in guides)
    audit = AUDIT.read_text()
    audited = set(re.findall(r"^#print axioms (\S+)", audit, re.MULTILINE))
    imports = set(re.findall(r"^(?:public\s+)?import (\S+)", audit, re.MULTILINE))
    declarations = theorem_count = 0
    entries = sorted(ENTRIES.glob("*.lean"))
    for entry in entries:
        if f"]({entry.name})" not in index:
            errors.append(f"{entry.name}: missing from the paper guide")
        if f"CoCulture.Paper.{entry.stem}" not in imports:
            errors.append(f"{entry.name}: not imported by the paper audit")
        source = entry.read_text()
        for match in DECLARATION.finditer(source):
            kind, name = match.groups()
            declarations += 1
            line = source.count("\n", 0, match.start()) + 1
            if f"[`{name}`]({entry.name}#L{line})" not in proofs:
                errors.append(f"{entry.name}: missing or stale proof-guide entry for {name}")
            if kind == "theorem":
                theorem_count += 1
                if f"CoCulture.Paper.{entry.stem}.{name}" not in audited:
                    errors.append(f"{entry.name}: {name} is missing from the axiom audit")
    errors.extend(badge_errors(PAPER_TEX))
    if errors:
        print("\n".join(errors), file=sys.stderr)
        return 1
    print(f"Paper guide passed: {len(entries)} entry files, {declarations} declarations, "
          f"{theorem_count} audited theorems; source links, line anchors, and badges checked.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
