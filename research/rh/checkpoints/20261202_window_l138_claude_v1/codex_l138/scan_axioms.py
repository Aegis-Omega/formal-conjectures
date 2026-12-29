"""Read complete Lean axiom lists, including lists wrapped over several lines."""
import argparse
from collections import Counter
from pathlib import Path
import re

REPORT = re.compile(
    r"^'([^\r\n]+?)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|"
    r"does not depend on any axioms)",
    re.MULTILINE,
)
REPORT_START = re.compile(
    r"^'[^\r\n]+?'\s+(?:depends on axioms:|does not depend on any axioms)",
    re.MULTILINE,
)
STANDARD = frozenset(("propext", "Classical.choice", "Quot.sound"))

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--count", type=int)
    parser.add_argument("--files", type=int)
    parser.add_argument("--exact-standard", action="store_true")
    args = parser.parse_args()
    files = sorted(args.directory.rglob("*.log"))
    if not files:
        parser.error(f"No logs found under {args.directory}")
    totals = Counter()
    failures = []
    for path in files:
        content = path.read_text(encoding="utf-8", errors="replace")
        reports = REPORT.findall(content)
        if len(REPORT_START.findall(content)) != len(reports):
            failures.append(f"{path}: incomplete axiom report")
        for declaration, raw in reports:
            axioms = tuple(item.strip() for item in raw.split(",") if item.strip())
            totals[axioms] += 1
            unique = frozenset(axioms)
            if (not unique <= STANDARD or len(unique) != len(axioms)
                    or (args.exact_standard and unique != STANDARD)):
                failures.append(f"{path}: {declaration}: [{', '.join(axioms)}]")
    count = sum(totals.values())
    print(f"logs={len(files)} axiom_reports={count}")
    for axioms, n in sorted(totals.items()):
        print(f"{n:>5} [{', '.join(axioms)}]")
    if args.count is not None and args.count != count:
        failures.append(f"Expected {args.count} reports, found {count}")
    if args.files is not None and args.files != len(files):
        failures.append(f"Expected {args.files} logs, found {len(files)}")
    for failure in failures:
        print(failure)
    return int(bool(failures))

if __name__ == "__main__":
    raise SystemExit(main())
