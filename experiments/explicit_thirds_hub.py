"""Check a graph-local thirds point on the physical three-hole exact-cover rows."""

from collections import Counter
from itertools import combinations, product
import shutil
import subprocess

from one_defect_exact_covers import compile_instance


def graph_clauses(n, edges, probes):
    def bit(v, color):
        return 1 + 3*v + color

    rows = []
    literals = []
    for v in range(n):
        rows.append([bit(v, c) for c in range(3)])
        literals.append([(1, 0, 0), (0, 1, 0), (0, 0, 1)])
        for c, d in combinations(range(3), 2):
            rows.append([-bit(v, c), -bit(v, d)])
            literals.append([(0, 1), (1, 0), (1, 1)])
    for v, w in edges:
        for c in range(3):
            rows.append([-bit(v, c), -bit(w, c)])
            literals.append([(0, 1), (1, 0), (1, 1)])
    if probes:
        for i in range(1, 3*n + 1):
            rows.append([i, -i])
            literals.append([(1, 0), (0, 1), (0, 1)])
    return rows, literals


def canonical_logical(bits, tables, mass):
    # Counts are 0/1 for one true word or integer numerators over three local words.
    rows = [(0, mass, 0), (0, mass, 0), (mass, 0, 0)]
    helpers = []
    guarded = []
    for table in tables:
        assert len(table) == mass
        if len(table[0]) == 3:
            helper = [1 - truth[0] for truth in table]
            helpers.append(sum(helper))
            guarded.append([(0, truth[0], h) for truth, h in zip(table, helper)])
            guarded.append([(1-h, truth[1], truth[2]) for truth, h in zip(table, helper)])
        else:
            assert len(table[0]) == 2
            guarded.append([(0, a, b) for a, b in table])
    # The physical compiler orders the guard directly after the source variables.
    for value in [*bits, 0, *helpers]:
        rows.append((value, mass-value, 0))
    guarded.append([(1, 1, 1)] * mass)
    for table in guarded:
        selectors = [[int(k == truth.index(1)) for k in range(3)] for truth in table]
        rows.append(tuple(sum(choice[k] for choice in selectors) for k in range(3)))
        for k in range(3):
            selected = sum(choice[k] for choice in selectors)
            true = sum(truth[k] for truth in table)
            rows.append((selected, mass-true, true-selected))
    assert all(sum(row) == mass and min(row) >= 0 for row in rows)
    return rows


def physical_extension(rows, logical, mass):
    word = [None] * len(rows)

    def assign(i, value):
        assert word[i] is None or word[i] == value
        word[i] = value

    # The actual OD emitter first triples its ordinary point rows.
    for i, row in enumerate(logical):
        for physical in rows[3*i:3*i+3]:
            for v, value in zip(physical, row):
                assign(v, value)
    # Each remaining block is a three-terminal equality with two private triples.
    for i in range(3*len(logical), len(rows), 3):
        bundle = rows[i:i+3]
        b, c = bundle[0][1:]
        value = word[bundle[0][0]]
        assert value is not None
        assert all(row[1:] == [b, c] and word[row[0]] == value for row in bundle)
        assign(b, mass-value)
        assign(c, 0)
    assert all(x is not None and 0 <= x <= mass for x in word)
    assert all(sum(word[v] for v in row) == mass for row in rows)
    return word


def affine_wires(rows, signed, pack, weights):
    lines = [[3*i+j for i, j in product(range(3), repeat=2)
              if (i, j, (i-j) % 3)[axis] == z] for axis, z in product(range(3), repeat=2)]
    colors = [(i+j) % 3 for i, j in product(range(3), repeat=2)]
    raw = [list(row) for row in rows]
    vectors = [(1, list(signed)), (1, list(pack))] + [(a, list(w)) for a, w in weights]
    for j, row in enumerate(rows):
        for k, v in enumerate(row):
            if signed[v] < 0:
                continue
            start = len(vectors[0][1])
            for mass, vector in vectors:
                count = vector[v]
                vector.extend(count if color == 0 else mass-count if color == 1 else 0
                              for color in colors)
            raw[j][k] = start
            raw.extend([v if idx == 0 and i == 0 else start+i for i in line]
                       for idx, line in enumerate(lines))
    assert len(raw) == len(vectors[0][1])
    assert all(sum(vectors[0][1][i] for i in row) == 1 for row in raw)
    coverage = Counter(sum(vectors[1][1][i] for i in row) for row in raw)
    assert coverage == {0: 3, 1: len(raw)-3}
    for mass, vector in vectors[2:]:
        assert all(sum(vector[i] for i in row) == mass for row in raw)
    if len(weights) == 4:
        assert all(a == b+c+d for a, b, c, d in zip(*(w for _, w in vectors[2:])))
    return len(raw)


def exhaustive_colors(n, edges):
    return [word for word in product(range(3), repeat=n)
            if all(word[v] != word[w] for v, w in edges)]


def raw_feasible(rows):
    solver = shutil.which("z3")
    assert solver, "The physical negative controls use z3."
    text = ["(set-logic QF_FD)"]
    text += [f"(declare-const b{i} Bool)" for i in range(len(rows))]
    for row in rows:
        args = " ".join(f"b{i}" for i in row)
        text.extend((f"(assert (or {args}))", f"(assert ((_ at-most 1) {args}))"))
    text.append("(check-sat)")
    out = subprocess.run([solver, "-in"], input="\n".join(text), text=True,
                         check=True, capture_output=True)
    assert out.stdout.strip() in {"sat", "unsat"}
    return out.stdout.strip() == "sat"


def test_case(n, edges, probes, wire):
    clauses, tables = graph_clauses(n, edges, probes)
    raw, signed, removed = compile_instance(3*n, clauses)
    packing = [int(value == 1 and i not in removed) for i, value in enumerate(signed)]
    local = physical_extension(raw, canonical_logical([1]*(3*n), tables, 3), 3)
    assert sum(local) == len(raw) and sum(packing) == len(raw)//3-1
    solutions = exhaustive_colors(n, edges)
    assert raw_feasible(raw) == bool(solutions)
    orbits = {}
    for solution in solutions:
        rotations = [tuple((v+k) % 3 for v in solution) for k in range(3)]
        orbits[min(rotations)] = rotations
    words = []
    for rotations in orbits.values():
        words = []
        for solution in rotations:
            bits = [int(v == c) for v in solution for c in range(3)]
            samples = [[tuple(bits[abs(t)-1] if t > 0 else 1-bits[-t-1] for t in row)]
                       for row in clauses]
            words.append(physical_extension(raw, canonical_logical(bits, samples, 1), 1))
        assert all(numerator == a+b+c for numerator, a, b, c in zip(local, *words))
    wired = affine_wires(raw, signed, packing, [(3, local)]+[(1, w) for w in words]) if wire else 0
    return len(raw), len(solutions), len(orbits), wired, Counter(local)


if __name__ == "__main__":
    k4 = list(combinations(range(4), 2))
    examples = [(1, [], False, False),
                (2, [(0, 1)], True, True),
                (3, list(combinations(range(3), 2)), False, False),
                (4, [(0, 1), (1, 2), (2, 3), (3, 0)], True, False),
                (4, k4, False, True),
                (5, k4 + [(3, 4)], True, False),
                (6, [(i, (i+1) % 5) for i in range(5)] + [(5, i) for i in range(5)],
                 False, False)]
    results = [test_case(*case) for case in examples]
    print(f"{len(results)} physical inputs, {sum(s == 0 for _, s, _, _, _ in results)} NO, "
          f"{sum(n for n, _, _, _, _ in results)} raw points, "
          f"{sum(k for _, k, _, _, _ in results)} actual perfect words, "
          f"{sum(k for _, _, k, _, _ in results)} three-word orbits, "
          f"{sum(k for _, _, _, k, _ in results)} linearized wire points")
    print("thirds numerators across raw coordinates", dict(sum((r[-1] for r in results), Counter())))
