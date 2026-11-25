#!/usr/bin/env python3
"""Compare branching, propagation, splitting and exact residual matching on Lean's raw words.

From the repository root run python3 scripts/sharing_circle_baseline.py. By default it checks
20 files in four branch orders. Counts measure forks, component splits and matching
calls. The finite matching fallback memoizes an exact recurrence. On the default
census every call receives one residual junction.
"""

import argparse
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, product
from pathlib import Path
import shutil
import subprocess


def require(ok, message):
    if not ok:
        raise ValueError(message)


def decode_rows(bits):
    """Read the self-delimiting clause/literal/name frames of HistoryCNF.serialize."""
    require(set(bits) <= {"0", "1"}, "Invalid binary word")
    cursor = 0

    def read_bit():
        nonlocal cursor
        require(cursor < len(bits), "Truncated binary word")
        bit = bits[cursor] == "1"
        cursor += 1
        return bit

    formula = []
    while read_bit():
        clause = []
        while read_bit():
            sign = read_bit()
            name = 0
            offset = 0
            while read_bit():
                name |= int(read_bit()) << offset
                offset += 1
            clause.append((name, sign))
        formula.append(clause)
    require(cursor == len(bits), "Data after the final clause")
    return formula


def junctions(formula):
    """Check every literal of the four original CNF rows before contracting a block."""
    require(len(formula) % 4 == 0, "Incomplete block")
    result = []
    for start in range(0, len(formula), 4):
        positive, *negative = formula[start : start + 4]
        names = [v for v, _ in positive]
        require(len(names) == len(set(names)) == 3, "Expected three distinct names")
        require(all(sign for _, sign in positive), "Expected positive ternary row")
        require(all(not sign for row in negative for _, sign in row), "Unexpected pair polarity")
        pairs = {tuple(sorted(v for v, _ in row)) for row in negative}
        require(pairs == set(combinations(sorted(names), 2)), "Missing negative pair")
        result.append(frozenset(names))
    require(len(set(result)) == len(result), "Repeated junction")
    return tuple(result)


def propagate(rows, seed):
    """Close the exact-one rules, including units created by earlier assignments."""
    fixed = dict(seed)
    while True:
        previous = len(fixed)
        residual = []
        for row in rows:
            ones = sum(fixed.get(v, False) for v in row)
            free = row.difference(fixed)
            if ones > 1 or (not ones and not free):
                return None, fixed
            if ones:
                fixed.update(dict.fromkeys(free, False))
            elif len(free) == 1:
                fixed[next(iter(free))] = True
            else:
                residual.append(free)
        if len(fixed) == previous:
            return tuple(dict.fromkeys(residual)), fixed


def components(rows, incident):
    unseen = set(range(len(rows)))
    parts = []
    while unseen:
        start = min(unseen)
        pending = [start]
        indices = {start}
        unseen.remove(start)
        while pending:
            for v in rows[pending.pop()]:
                neighbors = unseen.intersection(incident[v])
                indices.update(neighbors)
                pending.extend(neighbors)
                unseen.difference_update(neighbors)
        parts.append(tuple(rows[i] for i in sorted(indices)))
    return parts


def matching(rows, incident):
    # A one-use name can satisfy its own otherwise unmatched junction. Every
    # junction without such a name must occur in one edge of the matching.
    mandatory = frozenset(i for i, row in enumerate(rows) if all(len(incident[v]) == 2 for v in row))
    neighbors = [set() for _ in rows]
    for ends in incident.values():
        if len(ends) == 2:
            i, j = ends
            neighbors[i].add(j)
            neighbors[j].add(i)

    @lru_cache(None)
    def covers(available):
        required = available & mandatory
        if not required:
            return True
        i = min(required, key=lambda v: (len(neighbors[v] & available), v))
        return any(covers(available - {i, j}) for j in neighbors[i] & available)

    return covers(frozenset(range(len(rows))))


def solve(rows, seed, high_address, false_first, count):
    rows, _ = propagate(rows, seed)
    if rows is None:
        return False
    if not rows:
        return True
    incident = defaultdict(list)
    for i, row in enumerate(rows):
        for v in row:
            incident[v].append(i)
    parts = components(rows, incident)
    if len(parts) > 1:
        count["splits"] += 1
        return all(solve(part, {}, high_address, false_first, count) for part in parts)
    degree = max(map(len, incident.values()))
    if degree <= 2:
        count["matching"] += 1
        count["matching_width"] = max(count["matching_width"], len(rows))
        return matching(rows, incident)

    pick = max if high_address else min
    var = pick(v for v in incident if len(incident[v]) == degree)
    count["forks"] += 1
    return any(solve(rows, {var: bit}, high_address, false_first, count)
               for bit in (not false_first, false_first))


def check_file(n, yes, bits):
    rows = junctions(decode_rows(bits))
    uses = Counter(v for row in rows for v in row)
    require(Counter(uses.values()) == {3: n, 2: 3*n}, "Unexpected sharing counts")
    if n >= 12:
        residual, assigned = propagate(rows, {12: True})
        require(residual is not None and set(assigned) == {4, 8, 12, 16, 13, 17, 21, 14, 15},
                "Full unit propagation differs from the nine-name prediction")

    reports = []
    for high_address, false_first in product((False, True), repeat=2):
        count = Counter()
        require(solve(rows, {}, high_address, false_first, count) == yes,
                f"Baseline and raw scanner disagree at circumference {n}")
        reports.append(count)
    if n == 30:
        expected = ([10, 11, 10, 11], [20]*4) if yes else ([11]*4, [0]*4)
        actual = ([r["forks"] for r in reports], [r["matching"] for r in reports])
        require(len(bits) == 12769 and actual == expected, "Circumference-30 regression changed")
    return reports


def span(reports, metric):
    values = [r[metric] for r in reports]
    low, high = min(values), max(values)
    return str(low) if low == high else f"{low}–{high}"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--pairs", type=int, default=10, help="number of YES/NO pairs beginning at circumference 3")
    parser.add_argument("--lake", help="path to the Lake executable")
    args = parser.parse_args()
    require(args.pairs >= 1, "Use at least one pair")
    repo = Path(__file__).resolve().parents[1]
    lake = args.lake or shutil.which("lake") or str(Path.home() / ".elan" / "bin" / "lake")
    subprocess.run([lake, "-KwarningAsError=true", "build", "PhysicalPnp.SharingCircleNative"],
                   cwd=repo, check=True)
    raw = subprocess.run([lake, "env", "lean", "-DwarningAsError=true", "--run",
                          "scripts/SharingCircleWords.lean", str(args.pairs)],
                         cwd=repo, check=True, capture_output=True, text=True).stdout
    lines = raw.splitlines()
    require(len(lines) == 2*args.pairs, "Unexpected number of files")
    print("circumference verdict raw_bits forks splits matching_calls max_matching_rows")
    previous = None
    for index, line in enumerate(lines):
        tag, verdict, bits = line.split("\t")
        n, yes = 3*(index//2 + 1), bool(index % 2)
        require((int(tag), verdict) == (n, str(int(yes))), "Unexpected raw file or native verdict")
        if yes:
            require(previous == len(bits), "Matched binary file lengths differ")
        previous = len(bits)
        reports = check_file(n, yes, bits)
        print(n, "YES" if yes else "NO", len(bits),
              *(span(reports, key) for key in ("forks", "splits", "matching", "matching_width")))
    print(f"Checked {len(lines)} raw words in {4*len(lines)} runs.")


if __name__ == "__main__":
    main()
