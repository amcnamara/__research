"""Literal sections, static consistency and a false majority bit on both signed prints."""
from collections import Counter
from itertools import product, combinations
from random import Random

from lifting_a_false_pin_with_signed_pairs_through_both_girth_caps import arrays
from reading_three_girth_ports_from_the_signed_rare_rows import (
    expand, read, literal_score, transformed, printed_rows)
from signed_and_rational_pairs_on_the_same_false_triple import core, tests
from testing_unique_matching_extensions_at_girth_eight_and_ten import SOCKETS, cap


def colour():
    # One colour, with two dummy pure rows. Enumerate the actual local clauses.
    clauses = printed_rows(1, [(0, 0, 0)] * 3)
    clauses = clauses[:9] + clauses[-4:]
    ok = {i: [] for i in range(3)}
    for values in product(range(2), repeat=9):
        if literal_score(clauses, dict(enumerate(values, 1))):
            continue
        rare = values[::3]
        assert sum(rare) <= 1
        if any(rare):
            i = rare.index(1)
            assert values[3*i+1:3*i+3] == (0, 0)
            assert values[3*((i+1) % 3)+1] == 1
            ok[i].append(values)
    assert list(map(len, ok.values())) == [5, 5, 5]
    # Type zero is true and one is false. A positive indicator j has type 2+2*j.
    lookup = {tuple([(1, 0)[b]]*3): b for b in range(2)}
    for i, f in product(range(3), range(2)):
        lookup[tuple(int(i == j) ^ f for j in range(3))] = 2+2*i+f
    sections = []
    for choices in product(*ok.values()):
        literals = tuple(lookup[v] for v in zip(*choices))
        assert literals[::3] == (2, 4, 6)
        for i, row in enumerate(choices):
            assert tuple(int(t < 2 or t//2 == i+1) ^ (t & 1) for t in literals) == row
        sections.append(literals)
    assert len(set(sections)) == 125
    print("sections", len(sections), "majority columns", 6*len(sections))
    return sections


def three(rows, a, b, signs):
    # Different classes disjoint, both rare names a,b assigned the same class.
    # Check all clauses, with the sign switches applied at the public names.
    def tag(i):
        return a if i == b else i
    actual = {abs(v): (tag(i), int(v < 0)) for i, v in signs.items()}
    for row in rows:
        tags = [actual[abs(x)][0] for x in row]
        assert len(set(tags)) == 3
        assert all(any((j == t) ^ actual[abs(x)][1] ^ (x < 0)
                       for t, x in zip(tags, row)) for j in tags)
    assert a != b and tag(a) == tag(b)


def literal_probes(R, P):
    """One new integral vector for each positive single event, including negations."""
    import z3
    n = len(R)
    x = [z3.Int(f"z{i}") for i in range(n)]
    t = [1, 0]
    for bit in x:
        t.extend((bit, 1-bit))
    solver = z3.Solver()
    solver.add(*(sum(x[j] for j in row) == 1 for row in R))
    probes = 0
    for a, row in enumerate(P):
        if not row[0]:
            continue
        assert solver.check(*[v == 0 for v, p in zip(t, row) if not p]) == z3.sat
        model = solver.model()
        values = [model[xi].as_long() for xi in x]
        lifted = [1, 0] + [v for b in values for v in (b, 1-b)]
        assert lifted[a] == 1 and lifted[4] == 1
        assert all(p or not v for p, v in zip(row, lifted))
        assert all(sum(values[i] for i in J) == 1 for J in R)
        probes += 1
    print("supported literal probes", probes)


def closure(cap):
    """Dynamic multilinear PC on one actual colour, including degree falls."""
    clauses = printed_rows(1, [(0, 0, 0)] * 3)
    clauses = clauses[:9] + clauses[-4:]
    # Index a monomial by its variable subset. Highest bit is highest degree.
    masks = sorted(range(512), key=int.bit_count)
    place = {m: 1 << i for i, m in enumerate(masks)}
    bound = 1 << sum(m.bit_count() < cap for m in masks)

    def times(row, x):
        out = 0
        while row:
            low = row & -row
            out ^= place[masks[low.bit_length()-1] | x]
            row -= low
        return out

    base = {}

    def reduce(row):
        while row and row.bit_length() in base:
            row ^= base[row.bit_length()]
        return row

    def add(row):
        row = reduce(row)
        if row:
            base[row.bit_length()] = row

    for clause in clauses:
        row = place[0]
        for lit in clause:
            row = times(row, 1 << (abs(lit)-1)) ^ (row if lit > 0 else 0)
        add(row)
    history = []
    while len(base) not in history:
        history.append(len(base))
        for row in tuple(base.values()):
            if row < bound:
                for i in range(9):
                    add(times(row, 1 << i))
    # x0 (1-u1), x0 x1 where u1 is the next first majority.
    for target in (place[1] ^ place[1+16], place[1+8]):
        assert bool(reduce(target)) == (cap == 3)
    print("binary dynamic cap", cap, "ranks", history)


def hostile_colour(code, ports, layers):
    old = core()
    n = len(code)
    T = expand(old, n, ports, layers)
    types = [1-b if b < 2 else b+2*i for i in range(len(old)) for b in code]
    # Use an internal colour on the second old bit. Make its cyclic order
    # (complement, positive, constant zero) by permuting the triple list.
    spot = next(row for row in layers[2] if {code[j] for j in row} == {0, 2, 3})
    lead = [n+next(j for j in spot if code[j] == b) for b in (3, 2, 0)]
    perm = lead + [i for i in range(len(T)) if i not in lead]
    return [T[i] for i in perm], [types[i] for i in perm]


def lift_sections(sections, groups, types):
    # Applications use arbitrary, often noncanonical, sections per colour.
    rng = Random(533017)
    written = {}
    for g, J in enumerate(groups):
        chosen = rng.choice(sections)
        if g == 0:
            assert J == [0, 1, 2] and [types[i] for i in J] == [5, 4, 1]
        for j, i in enumerate(J):
            for k in range(3):
                t = chosen[3*j+k]
                written[3*i+k+1] = t if t < 2 else types[J[t//2-1]] ^ (t & 1)
    assert len(written) == 3*len(types)
    # u at the middle position reads either the first position or the
    # complement of the second position. Both are not-x on this fibre.
    assert written[5] == 5
    return written


def audit(g, sections, T, types, arrays):
    q = len(T)//3
    groups = [[[] for _ in range(q)] for _ in range(3)]
    for i, triple in enumerate(T):
        for j, t in enumerate(triple):
            groups[j][t].append(i)
    assert all(len(J) == 3 for layer in groups for J in layer)
    groups[2].sort(key=lambda J: J[0])
    written = lift_sections(sections, groups[2], types)
    plain = printed_rows(q, T)
    P, Z = arrays
    for L in P, Z:
        for row in {tuple(types[i] for i in J) for layer in groups for J in layer}:
            # Single row extension conditional on either value of any one
            # literal, interpreted as a signed identity if L has negative entries.
            assert all(sum(line[t] for t in row) == line[0] for line in L)
            assert all(L[a][b] == 0 for a, b in combinations(row, 2))
    assert len(plain) == 15*q
    for seed, desired in [(37, 1), (38, -1)]:
        rows, sign = transformed(plain, Random(seed))
        if sign[5]*desired < 0:
            rows = tuple(tuple(-x if abs(x) == abs(sign[5]) else x for x in r) for r in rows)
            sign[5] *= -1
        codes = {abs(sign[j]): t ^ int(sign[j] < 0) for j, t in written.items()}
        # Pair tables, including both Boolean values and every repeated pair.
        many = Counter(codes.values())
        assert P[codes[abs(sign[5])]][0] == int(desired < 0)*P[0][0]
        assert Z[codes[abs(sign[5])]][0] == int(desired < 0)
        counts = []
        for L in P, Z:
            assert all(L[x][x] == L[x][0] for x in many)
            counts.append(sum(a*b for i, a in many.items() for j, b in many.items() if L[i][j]))
        # Public-only acquisition. No preimage or type data enter read.
        model, choices, pieces = read(rows)
        assert len(choices) == 12 and len(pieces) == 117
        for J in choices:
            word = model.old_word(J, pay=False)
            assert literal_score(rows, word) == 0
            assert word[abs(sign[1])] == int(sign[1] > 0)
            assert word[abs(sign[5])] == int(desired > 0)
        three(rows, 1, 4, sign)
        print("cap", g, "clauses", len(rows), "false pin", -sign[5],
              "covers", len(choices), "nonzero physical pairs", counts, flush=True)


if __name__ == "__main__":
    sections = colour()
    closure(3)
    closure(4)
    tables = arrays(tests(core()))
    literal_probes(tests(core()), tables[0])
    for g, slots in SOCKETS.items():
        audit(g, sections, *hostile_colour(*cap(slots)), tables)
