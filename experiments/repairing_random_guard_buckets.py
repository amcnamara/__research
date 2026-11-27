"""Deterministic common probe scrambler and finite raw bucket repairs."""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations, product
from math import comb, prod
from random import Random

from coded_tangent_readout import MUL, evaluate
from refuting_one_random_guard_bucket import forward, rank, transpose
from uniform_witness_fibers_for_native_switches import failures


@cache
def tail(free, bound):
    return Fraction(sum(comb(free, i) for i in range(min(free, bound)+1)), 1 << free)


@cache
def final_rows(n, first):
    return prod((1 - Fraction(1 << j, 1 << n) for j in range(first, n)), start=Fraction(1))


def conditional(n, d, tests, prefix, length):
    """Expected singularity and each individual low-weight event, row-major."""
    i, j = divmod(length, n)
    mask = (1 << n) - 1
    rows = [(prefix >> (r*n)) & mask for r in range(i)]
    partial = (prefix >> (i*n)) & ((1 << j)-1)
    if rank(rows) != i:
        nonsingular = Fraction()
    elif i == n:
        nonsingular = Fraction(1)
    else:
        projected = [r & ((1 << j)-1) for r in rows]
        s = rank(projected)
        in_span = rank(projected + [partial]) == s
        inside = Fraction(1 << (i-s), 1 << (n-j)) if in_span else Fraction()
        nonsingular = (1-inside)*final_rows(n, i+1)
    low = []
    for u in tests:
        last = u.bit_length()-1
        if last > i:
            low.append(tail(n, d-1))
        elif last == i:
            known = (transpose(rows, u) ^ partial) & ((1 << j)-1)
            low.append(tail(n-j, d-1-known.bit_count()))
        else:
            low.append(int(transpose(rows, u).bit_count() < d))
    return (1-nonsingular, *low)


def brute_conditionals():
    rng = Random(510510)
    checked = 0
    for n in (2, 3, 4):
        probes = [1, 3] if n == 2 else [1, 3, (1 << n)-1]
        d = n//2
        for length in range(n*n+1):
            if n == 4 and n*n-length > 9:
                continue
            prefixes = (range(1 << length) if n <= 3 else
                        rng.sample(range(1 << length), min(5, 1 << length)))
            for low in prefixes:
                total = [0] * (len(probes)+1)
                completions = 1 << (n*n-length)
                for hi in range(completions):
                    packed = low | hi << length
                    rows = [(packed >> (j*n)) & ((1 << n)-1) for j in range(n)]
                    total[0] += rank(rows) < n
                    for k, u in enumerate(probes, 1):
                        total[k] += transpose(rows, u).bit_count() < d
                assert conditional(n, d, probes, low, length) == tuple(Fraction(v, completions) for v in total)
                checked += 1
    return checked


def choose_scrambler(n, d, probes):
    assert all(rank(p) == len(p) for p in probes)
    tests = sorted({transpose(p, s) for p in probes for s in range(1, 1 << len(p))})
    low = 0
    costs = conditional(n, d, tests, low, 0)
    assert sum(costs) < 1
    for length in range(n*n):
        children = [low, low | (1 << length)]
        events = [conditional(n, d, tests, child, length+1) for child in children]
        assert all(2*z == a+b for z, a, b in zip(costs, *events))
        select = min(range(2), key=lambda j: sum(events[j]))
        low, costs = children[select], events[select]
    rows = [(low >> (j*n)) & ((1 << n)-1) for j in range(n)]
    assert sum(costs) == 0 and rank(rows) == n
    transformed = [[transpose(rows, u) for u in p] for p in probes]
    assert all(transpose(p, s).bit_count() >= d for p in transformed for s in range(1, 1 << len(p)))
    return transformed


def field_layout():
    # Eight GF(8) coefficient slots. For every z,lambda compute both low
    # bits of lambda*P(z) on unit inputs to read off the binary probe matrix.
    n = 24
    probes = []
    for z, a in product(range(8), range(1, 8)):
        p = [0, 0]
        for j in range(n):
            coefficients = [0]*8
            coefficients[j//3] = 1 << (j%3)
            value = MUL[a][evaluate(coefficients, z)]
            for i in (0, 1):
                p[i] |= ((value >> i) & 1) << j
        probes.append(p)
    return n, probes


def dual_and_primal(p, n):
    columns = [forward(p, 1 << j) for j in range(n)]
    counts = Counter(columns)
    colors = sorted(counts)
    h = len(p)
    # A maximal rank-deficient retained set keeps every member of a retained
    # column type. Enumerating the types checks the primal deletion optimum.
    damage = min(n-sum(counts[c] for c in kept)
                 for k in range(len(colors)+1) for kept in combinations(colors, k) if rank(kept) < h)
    dual = min(transpose(p, v).bit_count() for v in range(1, 1 << h))
    assert damage == dual
    return columns, damage


def basis(columns, h, excluded):
    labels, selected = [], []
    for i, c in enumerate(columns):
        if i not in excluded and rank(labels + [c]) > len(labels):
            labels.append(c)
            selected.append(i)
            if len(labels) == h:
                break
    return selected


def repairs(p, sites):
    h = len(p)
    assert len(sites) == h
    changes = [sum(1 << j for j, i in zip(sites, pat) if i)
               for pat in product(range(2), repeat=h)]
    result = {forward(p, y): y for y in changes}
    assert len(result) == 1 << h
    return result


def basis_packing(p, n):
    cols, distance = dual_and_primal(p, n)
    used, bases = set(), []
    while len(selected := basis(cols, len(p), used)) == len(p):
        used.update(selected)
        bases.append(repairs(p, selected))
    assert len(used) >= distance and len(used) == len(bases)*len(p)
    return cols, distance, bases


def coordinates(x, group):
    return sum(((x >> j) & 1) << b for b, j in enumerate(group))


@cache
def triangle(literals):
    """Actually assign the three native private bits, minimizing raw failures."""
    y = min(range(8), key=lambda word: failures(literals, word, raw=True))
    bad = tuple(1-literals[i] + ((y >> i) & 1) + (1 ^ ((y >> ((i+1)%3)) & 1)) == 2 for i in range(3))
    assert sum(bad) == int(not any(literals))
    return bad


def one_clause(pattern, x):
    return triangle(tuple(((x ^ pattern) >> i) & 1 for i in range(3)))


def annotated_flags(p, x, original, scopes):
    # Each scope has all five orientations passing the original reference.
    # Their intersection is the singleton reference triple. Include two
    # original layers and a private triangle for each forbidden-corner clause.
    flags = []
    for group in scopes:
        ref = coordinates(original, group)
        val = coordinates(x, group)
        for signs in range(8):
            if (ref ^ signs).bit_count() == 2:
                continue
            bad = (val ^ signs).bit_count() == 2
            flags.extend([bad, bad])
            for wrong in (3, 5, 6):
                flags.extend(one_clause(signs ^ wrong, val))
    # Actual XOR gate clauses, each also printed as three native blocks.
    # All XOR values are evaluated at x; one final gate output per row is a tag.
    tags = 0
    for i, row in enumerate(p):
        slots = [j for j in range(row.bit_length()) if (row >> j) & 1]
        running = (x >> slots[0]) & 1
        for j in slots[1:]:
            b = (x >> j) & 1
            out = running ^ b
            value = running | b << 1 | out << 2
            for wrong in (1, 2, 4, 7):
                gate_flags = one_clause(wrong, value)
                assert not any(gate_flags)
                flags.extend(gate_flags)
            running = out
        tags |= running << i
    assert tags == forward(p, x)
    return flags


def annotated(p, n, left_only):
    cols, distance, bases = basis_packing(p, n)
    h = len(p)
    if left_only:
        scopes = [(j, n+j, 2*n+j) for j in range(n)]
    else:
        scopes = [(j, n//3+j, 2*n//3+j) for j in range(n//3)]
    original = Random(543219+n).getrandbits((3 if left_only else 1)*n)
    for group in scopes:
        ref = coordinates(original, group)
        signs = [s for s in range(8) if (ref ^ s).bit_count() != 2]
        assert [w for w in range(8) if all((w ^ s).bit_count() != 2 for s in signs)] == [ref]
    assert not any(annotated_flags(p, original, original, scopes))
    wr = forward(p, original)
    checks = 0
    arity = 1 if left_only else 3
    for b in range(1 << h):
        individual = None
        for change_map in bases:
            delta = change_map[wr ^ b]
            assert delta.bit_count() <= h and not delta >> n
            x = original ^ delta
            assert forward(p, x) == b
            flags = annotated_flags(p, x, original, scopes)
            assert any(flags) == (b != wr)
            if individual is None:
                individual = [0]*len(flags)
            individual = [s + int(t) for s, t in zip(individual, flags)]
        assert max(individual) <= arity
        assert Fraction(max(individual), len(bases)) <= Fraction(arity*h, distance)
        checks += len(individual)
    # Enumerate all small pairs of designated old tests, and every triple
    # in the three-site example. A protected old neighborhood covers every
    # annotated test mapped to it. Neutral XOR gates always pass above.
    neighborhoods = 0
    for k in range((2 if left_only else min(3,(distance-1)//3)) + 1):
        for chosen in combinations(scopes, k):
            fixed = {j for group in chosen for j in group if j < n}
            assert len(fixed) < distance
            change = repairs(p, basis(cols, h, fixed))
            for b in range(1 << h):
                x = original ^ change[wr ^ b]
                assert forward(p, x) == b
                assert all(coordinates(x, group) == coordinates(original, group) for group in chosen)
                neighborhoods += 1
    return checks, neighborhoods


def main():
    conditional_checks = brute_conditionals()
    n, probes = field_layout()
    field = choose_scrambler(n, 5, probes)
    stats = [basis_packing(p,n)[1:] for p in field]
    # A higher distance than 3h gives a nonvacuous per-block bound in the
    # finite example with changes allowed to either native site type.
    n, d = 36, 11
    probes = [(1, 2, 4), (1, 8, 16), (2, 32, 64), (1, 128)]
    wide = choose_scrambler(n, d, probes)
    packs = [basis_packing(p,n)[1:] for p in wide]
    small = [annotated(p,n,left_only) for p in wide for left_only in (False, True)]
    print(f'{conditional_checks:,} complete/suffix conditional comparisons. '
          f'{len(field)} GF(8) layout probes: minimum row distance {min(s[0] for s in stats)}, '
          f'at least {min(len(s[1]) for s in stats)} disjoint bases per probe.')
    print(f'Four {n}-coordinate probes: (deletion distance, disjoint bases) '
          f'{[(d,len(b)) for d,b in packs]}; {sum(a for a,_ in small):,} '
          f'bucket/printed-block checks and {sum(b for _,b in small):,} protected neighborhoods.')


if __name__ == '__main__':
    main()
