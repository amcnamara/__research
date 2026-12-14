"""A real common print order and a separate countercontrol for independent orders."""
from itertools import product
from math import comb
from random import Random

from check_reindexed_demand_positions_from_a_shortened_pad_set import composite
from common_old_zeros_from_unlabelled_scattered_coordinates import (
    align, covers, match_supports, physical_signatures, read_arm, splitter)
from joint_cover_on_reindexed_demand_checks import basis
from linear_support_by_two_recovered_evaluation_spaces import Layer, units
from old_demand_zeros_from_a_reservoir_without_order import seed_labels

D, M, K = 36, 10, 6
N = D*M
GRAPH = ((0, 1), (0, 2), (0, 3), (1, 2), (2, 3), (3, 1))
P = {3: tuple(range(6, 21)), 5: tuple(range(21, 36))}


def shifted(i):
    return i+1 if i % 3 < 2 else i-2


def wiring():
    # Place good guesses early in the deterministic injection order.
    # Both arms use this one permutation of the full physical register.
    leaders = []
    for q in (3, 5):
        first = seed_labels(q, P[q])
        print(q, "seed names", first)
        leaders.extend(M*(shifted(i) if q == 3 else i) for i in first)
    hidden = Random(717801).sample(range(N), N)
    return leaders+[i for i in hidden if i not in leaders]


def translated(coeffs, width):
    return [sum(comb(j, t)*coeffs[j*width+c] for j in range(t, K)) % 3
            for t in range(K) for c in range(width)]


def instance(q, order, no_overlap=False, *, private_unit=False):
    fixed = (6, 7, 8, 9) if q == 3 else (2, 3, 4, 9)
    if no_overlap:
        assert q == 5
        fixed = (2, 3, 4, 5)
    local = units(M)[0] if private_unit else tuple(int(i not in fixed) for i in range(M))
    r = Random(80214+q)
    lower = Layer(q, D, units(M)[1:5], K)
    upper = Layer(q, D, units(M)[5:], K)
    scales = [upper.vector(r.randrange(1, q**5)) for _ in range(D)]
    private = [(0,)*(i*M)+local+(0,)*(M*(D-i-1)) for i in range(D)]
    W = private+lower.generate([lower.vector(1)]*D)+upper.generate(scales)
    old = [tuple((i == v)-(j == v) for i, j in GRAPH)+(0,)*(D-6) for v in range(1, 4)]
    old.append(tuple(int(i >= 6 and i not in P[q]) for i in range(D)))
    old_rows = [tuple(a for x in w for a in (x,)*M) for w in old]
    signs = [r.choice((-1, 1)) for _ in range(N)]

    def hide(w, perm=order):
        return tuple(w[j]*a % q for j, a in zip(perm, signs))

    H = basis(q, map(hide, W+old_rows), N)
    if no_overlap:
        return H
    if q == 3:
        # An independent shift of all ternary block names preserves the
        # exact received row space with compatible new upper multipliers.
        alt_order = [M*shifted(shifted(i//M))+i % M for i in order]
        alt = private+lower.generate([lower.vector(1)]*D)
        alt += upper.generate([scales[shifted(i)] for i in range(D)])
        assert H == basis(q, (hide(v, alt_order) for v in alt+old_rows), N)
        print("alternate ternary basis identical")

    data = []
    for weights in product(range(q), repeat=4):
        coeffs = [r.randrange(q) for _ in W]
        word = hide(composite(q, W+old_rows, coeffs+list(weights)))
        truth = composite(q, old, weights)
        if q == 3:
            # Rebuild the very same full word under the independent
            # alternative, changing both polynomials by X -> X + 1.
            new_old = [weights[j] for j in (1, 2, 0, 3)]
            new = ([coeffs[shifted(i)] for i in range(D)]
                   + translated(coeffs[D:D+4*K], 4)
                   + translated(coeffs[D+4*K:], 5)+new_old)
            assert hide(composite(q, alt+old_rows, new), alt_order) == word
            assert composite(q, old, new_old) == tuple(truth[shifted(i)] for i in range(D))
        data.append((word, truth))
    return H, data


def check():
    order = wiring()
    # Only graph positions agree between the arms. In particular the
    # quinary free pads are scattered across the ternary zero pads.
    across = iter(Random(81103).sample(range(M*6, M*21), M*15))
    orders = {3: order, 5: [next(across) if i//M in P[3] else i for i in order]}
    actual = {q: {i: frozenset(j for j, a in enumerate(perm) if a//M == i)
                  for i in range(D)} for q, perm in orders.items()}
    assert not set(actual[3][i] for i in P[3]) & set(actual[5][i] for i in P[3])
    unlabelled = {q: frozenset(actual[q][i] for i in P[q]) for q in (3, 5)}
    unions = {q: frozenset().union(*unlabelled[q]) for q in (3, 5)}
    inputs = {q: instance(q, orders[q]) for q in (3, 5)}
    names = {q: physical_signatures(q, inputs[q][0], N, M, 1, unions[q])
             for q in (3, 5)}
    early = match_supports(names[3], names[5])
    assert len(early) == 6 and all(len(x & y) == 1 for x, y in early.items())
    bad = physical_signatures(5, instance(5, order, True), N, M, 1, unions[5], unions[3])
    assert len(bad) == 6 and all(u.isdisjoint(v) for u in names[3] for v in bad)
    try:
        match_supports(names[3], bad)
    except ValueError as e:
        assert str(e) == "ambiguous physical matching"
    else:
        raise AssertionError("lost inner promise gave a spurious match")
    print("early overlaps", len(early), "missing inner guarantee", 0)
    readers, decoded = {}, {}
    for q in (3, 5):
        H, data = inputs[q]
        print(q, "reading")
        got = read_arm(q, H, D, M, 1, 4, K, P[q], unlabelled[q])
        readers[q] = got
        print(q, "attempt", got.attempts, "graph supports", list(map(len, got.terms)))
        assert got.attempts == 1
        assert all(set(got.pads[i]) == actual[q][shifted(i) if q == 3 else i] for i in P[q])
        names = {C: next(i for i in range(6) if C <= actual[q][i]) for C in got.terms}
        assert len(names) == 6 and set(names.values()) == set(range(6))
        received = []
        for word, truth in data:
            scalar, graph = got.read(word)
            assert bool(scalar) == bool(truth[P[8-q][0]])
            assert all(bool(graph[C]) == bool(truth[names[C]]) for C in graph)
            received.append((word, truth, scalar, graph))
        decoded[q] = received

    pairs = align(readers[3], readers[5])
    assert pairs == early
    assert sorted(len(C & S) for C, S in pairs.items()) == [1]*6
    mismatch = good = 0
    checked = set()
    for (x, a, u, left), (y, b, v, right) in product(decoded[3], decoded[5]):
        trial = bool(u and v and all(left[C] or right[S] for C, S in pairs.items()))
        true = all(a[i] or b[i] for i in range(D))
        false = all(a[shifted(i)] or b[i] for i in range(D))
        assert trial == true
        good += true
        mismatch += true != false
        if (true, false) not in checked:
            assert covers(readers[3], readers[5], x, y) == true
            checked.add((true, false))
    print("one-name overlaps", len(pairs), "covers", good, "different", mismatch, "of", 81*625)
    assert len(checked) == 4 and mismatch == 8832 and good == 17472


def locators():
    # Random nonzero functionals of finite points, and poles exactly
    # on complete degrees. Check the actual summands in base coordinates.
    rng = Random(5118)
    cases = 0
    for q in (3, 5):
        s = 3
        E = Layer(q, 1, units(s), 1)
        for r in range(s):
            n = 6*s+r
            split = splitter(q, s, n)
            for size in range(4):
                for trial in range(8):
                    points = [E.vector(i) for i in rng.sample(range(q**s), size)]
                    if size and r == 0 and trial % 2:
                        points[0] = None
                    parts = {}
                    for point in points:
                        a = E.vector(rng.randrange(1, q**s))
                        if point is None:
                            parts[point] = (0,)*(n-s)+a
                            continue
                        v = E.vector(1)
                        entries = []
                        while len(entries) < n:
                            for e in units(s):
                                entries.append(sum(x*y for x, y in zip(E.mul(v, e), a)) % q)
                            v = E.mul(v, point)
                        parts[point] = tuple(entries[:n])
                    total = tuple(sum(row[i] for row in parts.values()) % q for i in range(n))
                    assert split(total) == parts
                    cases += 1
    print("locator cases", cases)


if __name__ == "__main__":
    locators()
    check()
