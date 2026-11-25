#!/usr/bin/env python3
"""Compare ordinary field elimination and graph ordering on Lean's six-lane SAT files."""

import argparse
from collections import Counter, defaultdict
from itertools import combinations, product
from pathlib import Path
import random
import shutil
import subprocess

from crossed_wiring_baseline import encode, rename
from sharing_circle_baseline import decode_rows, require


def exact_one(formula):
    """Recover the positive triples and check that their exclusion clauses match."""
    rows = []
    exclusions = set()
    for clause in formula:
        names = tuple(sorted(name for name, _ in clause))
        signs = {sign for _, sign in clause}
        require(len(names) == len(set(names)), "A source clause repeats a name")
        if len(names) == 3 and signs == {True}:
            rows.append(names)
        else:
            require(len(names) == 2 and signs == {False}, "Unexpected signed clause")
            exclusions.add(names)
    require(exclusions == {pair for row in rows for pair in combinations(row, 2)},
            "Pair clauses disagree with the exact-one semantics")
    return rows


def reduce_private(rows):
    """Remove two equality-link triples whenever their shared pair is private."""
    total = 0
    while True:
        counts = Counter(name for row in rows for name in row)
        pairs = defaultdict(list)
        for i, row in enumerate(rows):
            if len(set(row)) == 3:
                for a, b in combinations(sorted(row), 2):
                    if counts[a] == counts[b] == 2:
                        pairs[a, b].append(i)
        removed = set()
        parent = {}

        def find(name):
            while name in parent:
                name = parent[name]
            return name

        for pair, indices in sorted(pairs.items()):
            if len(indices) != 2 or any(i in removed for i in indices):
                continue
            a, b = [find(next(v for v in rows[i] if v not in pair)) for i in indices]
            if a != b:
                parent[max(a, b)] = min(a, b)
            removed.update(indices)
        if not removed:
            return rows, total
        total += len(removed) // 2
        rows = [tuple(find(v) for v in row) for i, row in enumerate(rows) if i not in removed]


def eliminate(rows):
    """Solve the affine relaxation over F3 and test two Boolean free-variable choices."""
    basis = {}
    updates = 0
    for row in rows:
        coeff = {v: n % 3 for v, n in Counter(row).items() if n % 3}
        rhs = 1
        while coeff:
            pivot = min(coeff)
            lead = coeff[pivot]
            if pivot not in basis:
                # The inverse of either nonzero element of F3 is itself.
                basis[pivot] = ({v: a * lead % 3 for v, a in coeff.items()}, rhs * lead % 3)
                break
            old, value = basis[pivot]
            rhs = (rhs - lead * value) % 3
            for v, a in old.items():
                value_at_v = (coeff.get(v, 0) - lead * a) % 3
                if value_at_v:
                    coeff[v] = value_at_v
                else:
                    coeff.pop(v, None)
            updates += len(old)
        else:
            if rhs:
                return "refuted", len(basis), updates
    names = {v for row in rows for v in row}
    for free in (0, 1):
        x = dict.fromkeys(names - basis.keys(), free)
        for pivot in sorted(basis, reverse=True):
            coeff, rhs = basis[pivot]
            x[pivot] = (rhs - sum(a * x[v] for v, a in coeff.items() if v != pivot)) % 3
        if all(x[v] < 2 for v in names) and all(sum(x[v] for v in row) == 1 for row in rows):
            return "witness", len(basis), updates
    return "consistent", len(basis), updates


def modular_feasible(equations, modulus):
    """Eliminate unit pivots and reduce any all-multiple-of-three rows to F3."""
    basis = {}
    pending = []
    updates = 0

    def clear(coeff, rhs):
        nonlocal updates
        while True:
            known = [v for v in coeff if v in basis]
            if not known:
                return rhs
            pivot = min(known, key=lambda v: basis[v][0])
            _, row, constant = basis[pivot]
            factor = coeff[pivot]
            rhs = (rhs - factor * constant) % modulus
            for v, a in row.items():
                new = (coeff.get(v, 0) - factor * a) % modulus
                if new:
                    coeff[v] = new
                else:
                    coeff.pop(v, None)
            updates += len(row)

    for row, rhs in equations:
        coeff = {v: a % modulus for v, a in row.items() if a % modulus}
        rhs = clear(coeff, rhs % modulus)
        units = [v for v, a in coeff.items() if a % 3]
        if units:
            pivot = min(units)
            inverse = pow(coeff[pivot], -1, modulus)
            basis[pivot] = (len(basis), {v: a * inverse % modulus for v, a in coeff.items()},
                            rhs * inverse % modulus)
        elif rhs % 3:
            return False, updates
        elif coeff or rhs:
            pending.append((coeff, rhs))

    # A later unit pivot can occur with a non-unit coefficient in an earlier row.
    # Clear those columns before passing constraints on the remaining names to F3.
    if pending:
        require(modulus == 9, "A non-unit nonzero coefficient appeared in F3")
        lifted = []
        for coeff, rhs in pending:
            rhs = clear(coeff, rhs)
            require(all(a % 3 == 0 for a in coeff.values()) and rhs % 3 == 0,
                    "Division by three would change the solution set")
            lifted.append(({v: a // 3 for v, a in coeff.items()}, rhs // 3))
        feasible, cost = modular_feasible(lifted, 3)
        return feasible, updates + cost
    return True, updates


def check_nine_elimination():
    rng = random.Random(39)
    for n in (1, 2, 3):
        for _ in range(20):
            equations = [({v: rng.randrange(9) for v in range(n)}, rng.randrange(9))
                         for _ in range(rng.randrange(1, 6))]
            exhaustive = any(all(sum(a * x[v] for v, a in row.items()) % 9 == rhs
                                 for row, rhs in equations) for x in product(range(9), repeat=n))
            require(modular_feasible(equations, 9)[0] == exhaustive,
                    "Modular elimination disagreed with exhaustive enumeration")


def boolean_conflict(rows):
    """A repeated variable in a positive exact-one triple has to be false."""
    off, on = set(), set()
    for row in rows:
        counts = Counter(row)
        off.update(v for v, count in counts.items() if count > 1)
        singles = [v for v, count in counts.items() if count == 1]
        if not singles:
            return True
        if len(singles) == 1:
            on.add(singles[0])
    return bool(on & off)


def width(rows):
    """Induced width of a computed minimum-degree order on the residual incidence graph."""
    names = {v: i for i, v in enumerate(sorted({v for row in rows for v in row}))}
    graph = {i: set() for i in range(len(names) + len(rows))}
    for j, row in enumerate(rows, start=len(names)):
        for v in row:
            graph[names[v]].add(j)
            graph[j].add(names[v])
    largest = 0
    while graph:
        v = min(graph, key=lambda i: (len(graph[i]), i))
        neighbors = graph.pop(v)
        largest = max(largest, len(neighbors))
        for u in neighbors:
            graph[u].remove(v)
            graph[u].update(neighbors - {u})
    return largest


def scrambled(raw, seed):
    rng = random.Random(seed)
    rows = decode_rows(rename(raw, seed))
    rng.shuffle(rows)
    for row in rows:
        rng.shuffle(row)
    return encode(rows)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--last", type=int, default=2, help="largest j, with square side 3*j+1")
    args = parser.parse_args()
    require(args.last >= 0, "Expected a nonnegative index")
    root = Path(__file__).resolve().parents[1]
    lake = shutil.which("lake") or str(Path.home() / ".elan/bin/lake")
    check_nine_elimination()
    subprocess.run([lake, "-KwarningAsError=true", "build", "PhysicalPnp.WiringNinePhasePort",
                    "PhysicalPnp.WiringIntegralControl"],
                   cwd=root, check=True, stdout=subprocess.DEVNULL)
    cmd = [lake, "env", "lean", "-s", "131072", "-DwarningAsError=true", "--run",
           "scripts/CrossingDefectWords.lean", str(args.last)]
    emitted = subprocess.run(cmd, cwd=root, text=True, stdout=subprocess.PIPE)
    if emitted.returncode:
        raise RuntimeError(emitted.stdout[-2000:])
    data = emitted.stdout
    print("family side decision spelling bits original_F3 pivots updates Z9 updates links residual_F3 pivots updates Z9 updates width local_conflict")
    for line in data.splitlines():
        family, size, truth, source = line.split("\t")
        for label, raw in (("canonical", source), ("scrambled", scrambled(source, 61 + int(size)))):
            original = exact_one(decode_rows(raw))
            reduced, links = reduce_private(original)
            full = eliminate(original)
            small = eliminate(reduced)
            full_nine = modular_feasible([(Counter(r), 1) for r in original], 9)
            small_nine = modular_feasible([(Counter(r), 1) for r in reduced], 9)
            expected_nine = truth == "true" or family == "integer"
            require(full_nine[0] == small_nine[0] == expected_nine, "Wrong mod-nine feasibility")
            if truth == "false" and family == "three":
                require(full[0] == small[0] == "refuted", "Affine contradiction was lost")
            elif truth == "false":
                require(full[0] == small[0] == "consistent", "Lost the affine false positive")
            else:
                require("refuted" not in (full[0], small[0]), "Rejected a known positive input")
            require(links >= 6 * int(size)**2, "Expected every original equality link to contract")
            conflict = boolean_conflict(reduced)
            if family == "integer":
                require(conflict == (truth == "false"), "Boolean pinning lost its two-row conflict")
            if truth == "true":
                require(not conflict, "A repeated-name check refuted a positive input")
            print(family, size, truth, label, len(raw), *full, *full_nine, links, *small,
                  *small_nine, width(reduced), conflict, flush=True)


if __name__ == "__main__":
    main()
