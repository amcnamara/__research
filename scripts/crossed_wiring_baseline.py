#!/usr/bin/env python3
"""Compare readers on canonical and injectively renamed twelve-station SAT files.

Run from the repository root. The field searches try Boolean free coordinates
of the reduced data equations. Incidence elimination and propagation see
the full original junctions. The finite tables are exact.
"""

import argparse
from collections import Counter
from itertools import product
from pathlib import Path
import random
import shutil
import subprocess

from sharing_circle_baseline import decode_rows, junctions, require, solve


def encode(rows):
    bits = []
    for row in rows:
        bits.append("1")
        for name, sign in row:
            bits.extend(("1", "1" if sign else "0"))
            while name:
                bits.extend(("1", "1" if name & 1 else "0"))
                name >>= 1
            bits.append("0")
        bits.append("0")
    return "".join(bits) + "0"


def rename(raw, seed):
    rows = decode_rows(raw)
    names = sorted({name for row in rows for name, _ in row})
    targets = [5 * i + 7 for i in range(len(names))]
    random.Random(seed).shuffle(targets)
    labels = dict(zip(names, targets, strict=True))
    mapped = [[(labels[v], sign) for v, sign in row] for row in rows]
    result = encode(mapped)
    require(decode_rows(result) == mapped, "Encoding failed to preserve renamed rows")
    return result


def recover(formula):
    # junctions independently verifies all four rows and every polarity.
    all_rows = junctions(formula)
    require(len(all_rows) % 36 == 0, "Incomplete twelve-station section")
    triples = [[v for v, _ in formula[i]] for i in range(0, len(formula), 4)]
    stations = list(zip(triples[::3], triples[1::3], triples[2::3], strict=True))
    labels = []
    for window, pair, copy in stations:
        require(window[0] == pair[0] and pair[1:] == copy[1:], "Broken copy equality")
        labels.append([pair[0], copy[0], *pair[1:]])
    require(len({x for group in labels for x in group}) == 4 * len(stations), "Duplicated private name")
    copies = {group[1]: i for i, group in enumerate(labels)}
    destinations = []
    for i, (window, _, _) in enumerate(stations):
        require(window[1] == labels[(i + 1) % len(stations)][0], "Successor edge leaves the circle")
        destinations.append(copies[window[2]])
    n = len(stations)
    require(sorted(destinations) == list(range(n)), "Copy wires are not a permutation")
    require(all(i//12 == j//12 for i, j in enumerate(destinations)), "Edge leaves its section")
    reduced = [(i, (i+1) % n, dest) for i, dest in enumerate(destinations)]
    return all_rows, reduced


def field_search(rows, modulus):
    n = len(rows)
    matrix = []
    for row in rows:
        r = [0] * (n+1)
        for v in row:
            r[v] += 1
        r[-1] = 1
        matrix.append(r)
    pivots = []
    for col in range(n):
        base = len(pivots)
        pivot = next((i for i in range(base, n) if matrix[i][col] % modulus), None)
        if pivot is None:
            continue
        matrix[base], matrix[pivot] = matrix[pivot], matrix[base]
        inv = pow(matrix[base][col], -1, modulus)
        pivotrow = [(v*inv) % modulus for v in matrix[base]]
        matrix[base] = pivotrow
        for i, row in enumerate(matrix):
            if i != base and row[col]:
                c = row[col]
                matrix[i] = [(a-c*b) % modulus for a, b in zip(row, pivotrow)]
        pivots.append(col)
    free = [i for i in range(n) if i not in pivots]
    if any(row[-1] and not any(row[:-1]) for row in matrix):
        return False, len(free), 0
    tests = [[(j, row[col]) for j, col in enumerate(free) if row[col]]
             for row in matrix[:len(pivots)]]
    trials = 0
    for assignment in product(range(2), repeat=len(free)):
        trials += 1
        if all((row[-1]-sum(c*assignment[j] for j, c in test)) % modulus in (0, 1)
               for row, test in zip(matrix, tests)):
            return True, len(free), trials
    return False, len(free), trials


def incidence_elimination(rows):
    # A junction vertex chooses the occupied socket, with domain {0,1,2}.
    # Each incidence edge enforces the corresponding equality to its site bit.
    names = {v: i for i, v in enumerate(sorted(set().union(*rows)))}
    nv = len(names)
    domain = [2]*nv + [3]*len(rows)
    graph = {v: set() for v in range(len(domain))}
    factors = []
    for j, row in enumerate(rows, nv):
        for port, v in enumerate(sorted(row)):
            i = names[v]
            graph[j].add(i)
            graph[i].add(j)
            factors.append(((i, j), {(b, t) for b in range(2) for t in range(3) if b == int(t == port)}))
    width = considered = visits = 0
    while graph:
        considered += len(graph)
        v = min(graph, key=lambda u: (len(graph[u]), u))
        border = sorted(graph.pop(v))
        width = max(width, len(border))
        for u in border:
            graph[u].discard(v)
            graph[u].update(w for w in border if w != u)
        old = [(scope, table) for scope, table in factors if v in scope]
        factors = [(scope, table) for scope, table in factors if v not in scope]
        order = [v, *border]
        tests = [(tuple(order.index(x) for x in scope), table) for scope, table in old]
        table = set()
        for other in product(*(range(domain[u]) for u in border)):
            for b in range(domain[v]):
                visits += 1
                candidate = (b, *other)
                if all(tuple(candidate[p] for p in positions) in ok for positions, ok in tests):
                    table.add(other)
                    break
        if not table:
            return False, width, considered, visits
        if border:
            factors.append((tuple(border), table))
    return True, width, considered, visits


def boundary(rows):
    products = [1, 1]
    residues = [1, 1]
    for start in range(0, len(rows), 12):
        block = rows[start:start+12]
        counts = [0, 0]
        for mask in range(4096):
            bits = [(mask >> i) & 1 for i in range(12)]
            if all(bits[i] + bits[(i+1) % 12] + bits[dest-start] == 1
                   for i, (_, _, dest) in enumerate(block)):
                counts[bits[0]] += 1
        for i, c in enumerate(counts):
            products[i] *= c
            while c and c % 5 == 0:
                c //= 5
            residues[i] = residues[i] * c % 5
    coeff = (residues[0]**2 - 2*residues[1]**2) % 5
    return coeff, sum(products) * 2**(8*(len(rows)//12))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--blocks", type=int, default=5)
    parser.add_argument("--lake")
    args = parser.parse_args()
    require(args.blocks > 0, "Use at least one block")
    repo = Path(__file__).resolve().parents[1]
    lake = args.lake or shutil.which("lake") or str(Path.home()/".elan"/"bin"/"lake")
    subprocess.run([lake, "-KwarningAsError=true", "build", "PhysicalPnp.WiringCrossedControls",
                    "PhysicalPnp.WiringTernaryRead"], cwd=repo, check=True, stdout=subprocess.DEVNULL)
    output = subprocess.run([lake, "env", "lean", "-DwarningAsError=true", "--run",
                             "scripts/CrossedWiringWords.lean", str(args.blocks)], cwd=repo, text=True,
                            stdout=subprocess.PIPE, check=True).stdout
    print("case k labels bits models c trace greedy d3 trials3 d5 trials5 width order_candidates tuples forks")
    tested = 0
    for line in output.splitlines():
        tag, k, c, trace, greedy, word = line.split("\t")
        for labels, raw in (("canonical", word), ("renamed", rename(word, 260 + int(k)))):
            full, reduced = recover(decode_rows(raw))
            coeff, models = boundary(reduced)
            yes = models > 0
            require(coeff == int(c) and (int(trace) != 0) == yes, "Curve and direct contraction disagree")
            require(greedy == "undecided" or (greedy == "witness") == yes, "Incorrect peeling verdict")
            f3, d3, t3 = field_search(reduced, 3)
            f5, d5, t5 = field_search(reduced, 5)
            feasible, width, scored, visits = incidence_elimination(full)
            require(f3 == f5 == feasible == yes, "A finite-field or incidence comparison disagreed")
            forks = []
            for high, neg in product((False, True), repeat=2):
                stats = Counter()
                require(solve(full, {}, high, neg, stats) == yes, "Ordinary propagation disagreed")
                forks.append(stats["forks"])
            print(tag, k, labels, len(raw), models, c, trace, greedy, d3, t3, d5, t5,
                  width, scored, visits, f"{min(forks)}-{max(forks)}", flush=True)
            tested += 1
    print(f"Checked {tested} files, {4*tested} branch-order runs and {tested} computed incidence orders.")


if __name__ == "__main__":
    main()
