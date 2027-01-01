#!/usr/bin/env python3
"""Check the output of `lake env lean scripts/print_kernel_axioms.lean`.

Usage: python3 scripts/check_kernel_axioms.py kernel_axioms.log

Passes only if:
  * at least one '#print axioms' result line is found (a silent or failed
    run cannot pass), and
  * every axiom named in those lines is in the standard set
    {propext, Quot.sound, Classical.choice}.
'sorryAx', any 'native_decide' axiom, or anything else makes it fail.
"""
import re
import sys

ALLOWED = {"propext", "Quot.sound", "Classical.choice"}

# "'Foo.bar' depends on axioms: [propext, Quot.sound]"
DEPENDS = re.compile(r"^'(?P<name>.+)' depends on axioms:\s*\[(?P<list>.*)\]\s*$")
# "'Foo.bar' does not depend on any axioms"
NONE = re.compile(r"^'(?P<name>.+)' does not depend on any axioms\s*$")
ANSI = re.compile(r"\x1b\[[0-9;]*[A-Za-z]")


def main(argv):
    if len(argv) != 2:
        print("usage: check_kernel_axioms.py <log>", file=sys.stderr)
        return 2
    try:
        with open(argv[1], encoding="utf-8", errors="replace") as f:
            raw = f.read()
    except OSError as e:
        print("FAIL: cannot read %s: %s" % (argv[1], e))
        return 1

    # Join lines so that an axiom list wrapped over several lines is one record.
    text = ANSI.sub("", raw).replace("\r", "")
    records = []
    buf = None
    for line in text.split("\n"):
        line = line.strip()
        if buf is None:
            if "depends on axioms:" in line and line.count("[") > line.count("]"):
                buf = line
                continue
            records.append(line)
        else:
            buf += " " + line
            if buf.count("]") >= buf.count("["):
                records.append(buf)
                buf = None
    if buf is not None:
        records.append(buf)

    found = 0
    bad = []
    all_axioms = set()
    print("Axiom results found:")
    for rec in records:
        m = DEPENDS.match(rec)
        if m:
            found += 1
            axioms = [a.strip() for a in m.group("list").split(",") if a.strip()]
            all_axioms.update(axioms)
            outside = [a for a in axioms if a not in ALLOWED]
            status = "OK" if not outside else "FAIL (outside standard set: %s)" % ", ".join(outside)
            print("  %s: [%s]  %s" % (m.group("name"), ", ".join(axioms), status))
            if outside:
                bad.append((m.group("name"), outside))
            continue
        m = NONE.match(rec)
        if m:
            found += 1
            print("  %s: []  OK (no axioms)" % m.group("name"))

    print("Distinct axioms seen: [%s]" % ", ".join(sorted(all_axioms)))
    print("Allowed axioms:       [%s]" % ", ".join(sorted(ALLOWED)))

    unparsed = [r for r in records if "depends on axioms" in r and not DEPENDS.match(r)]
    for r in unparsed:
        print("FAIL: could not parse axiom result line: %s" % r)
    if unparsed:
        return 1
    if found == 0:
        print("FAIL: no '#print axioms' result lines found in %s; "
              "the axiom script printed nothing usable." % argv[1])
        return 1
    if bad:
        for name, outside in bad:
            print("FAIL: %s depends on non-standard axiom(s): %s" % (name, ", ".join(outside)))
        return 1
    print("PASS: %d axiom result line(s), all within the standard set." % found)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
