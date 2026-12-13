"""Side-three Hall blocks. A local 32-run escape is a relaxation only."""

from collections import Counter
from functools import cache
from itertools import combinations, product
from random import Random

from check_eleven_hall_runs_on_two_free_three_by_three_blocks import PAIR, verified_pair
from check_hall_runs_on_ordered_triangular_blocks import worst_chain
from check_seventeen_runs_on_three_free_hall_blocks import assemble, faces
from check_the_seventeenth_hall_run_on_eleven_per_shore import decode_panels, native
from check_the_switch_on_three_free_hall_blocks import COST, WORDS, common, host, lift
from graphic_nullity_gates_for_bipartite_matching_witnesses import GateList
from hall_runs_on_ordered_triangular_blocks import local_starts, set_bits, submasks

# Single holes at cells 0 and 1, and their intersection.
MASK = (508, 510, 509)
FAVORITE = (None, 54, 46)


@cache
def losses(x, w):
    return tuple(a for a in submasks(x) if COST[a]+1 == COST[x] and w not in WORDS[a])


def valid_move(x, w, prior, allowed):
    for a in losses(x, w):
        if a in allowed and all(any(not a & ~b for b in losses(y, w)) for y in prior):
            return a
    return None


def reports(x):
    return sorted(w for w in WORDS[x] if w.bit_count() == 4)


def reach(top):
    possible = sorted(submasks(top))
    good = set()
    charge = [0, 0]
    for x in possible:
        prior = [y for y in possible if not x & ~y and COST[y] <= COST[x]+1]
        for w in reports(x):
            if valid_move(x, w, prior, good) is None:
                break
        else:
            good.add(x)
            charge[0] += len(reports(x))
            charge[1] += len(reports(x))*len(prior)
    return good, charge


def stability():
    # Let the witness range over the whole upper ideal. No assumption
    # that this witness is a setting our descent could itself visit.
    assert all(COST[x] <= COST[y] for y in WORDS for x in submasks(y))
    bad = [(x, w) for x in WORDS for w in reports(x)
           if valid_move(x, w, [y for y in WORDS if not x & ~y and COST[y] <= COST[x]+1],
                         WORDS) is None]
    assert len(bad) == 30 and len(set(x for x, _ in bad)) == 6
    assert all(COST[x] == 3 and x.bit_count() == 6 for x, _ in bad)
    assert (504, 46) in bad
    assert losses(508, 39) == (504,)
    assert valid_move(504, 46, [508, 505], WORDS) is None
    roots = {top: reach(top) for top in WORDS}
    assert all(x in g for x, (g, _) in roots.items())
    assert all(len(roots[x][0]) == n for x, n in [(511, 488), (510, 250), (508, 128)])
    print('Unrestricted failures, roots, reached-mask tests, reports, earlier choices',
          len(bad), len(roots), sum(len(g) for g, _ in roots.values()),
          *(sum(a[i] for _, a in roots.values()) for i in range(2)))


def four():
    # Axes 0 and 1 vary, axes 2 and 3 are held fixed at their chosen
    # punctures. Both cubes must read their own outside answer on
    # the shared high edge, in the very same four-block graph.
    counts = 0
    for i, j in combinations(range(4), 2):
        for a, b in product((1, 2), repeat=2):
            for edge in set(range(4)) - {i, j}:
                pair = []
                for value in (1, 2):
                    s = [value]*4
                    s[i], s[j], s[edge] = a, b, 0
                    assert sum(COST[MASK[z]] for z in s) == 16
                    pair.append(s)
                assert sum(x != y for x, y in zip(*pair)) == 1
                # Every candidate tag for the two faces, positive words
                # and negative wires alike, is indexed in the same order.
                outside = [{lift(12, 3*r, 3, w) for w in reports(MASK[pair[0][r]])}
                           for r in (i, j)]
                assert all(outside) and outside[0].isdisjoint(outside[1])
                counts += 1
    assert counts == 48
    print('Shared squares times directions on the four-cube', counts)


def relaxed(x):
    # Values 0, 1, 2 mean intersection, first puncture, second puncture.
    c, rest = x[0], x[1:]
    u, v = rest.count(1), rest.count(2)
    if v >= 3 or c == 2 and u+v:
        return 2, 2
    if c == 1 and u >= 3:
        return 2, 1
    if c == 2:
        return 1, 2
    return int(c+u+v > 0), 1


def change(x, i, a):
    return x[:i]+(a,)+x[i+1:]


def escape():
    assert all(COST[g] == 4 for g in MASK)
    assert all(common(MASK[a]) == {FAVORITE[a]} for a in (1, 2))
    choices = {x: relaxed(x) for x in product(range(3), repeat=6)}
    legal = host([3]*6)
    comparisons = changes = checks = 0
    for x, (s, a) in choices.items():
        word = lift(18, 0, 3, FAVORITE[a])
        raw = tuple(MASK[i] for i in x)
        assert word.bit_count() == 19
        assert all(legal(raw, i, j) for i, j in combinations(set_bits(word), 2))
        if s < 2:
            assert FAVORITE[a] in common(raw[0])
        for y in product(*[(0, j) if j else (0,) for j in x]):
            t, b = choices[y]
            comparisons += 1
            changes += a != b
            assert s >= t+(a != b)
    # For any independent aligned triple with all the remaining
    # coordinates fixed, at least one endpoint has to be two above price.
    triple = 0
    for chosen in combinations(range(6), 3):
        rest = sorted(set(range(6)) - set(chosen))
        for vals in product(range(3), repeat=3):
            line = []
            for var in product((1, 2), repeat=3):
                x = [0]*6
                for i, j in zip((*chosen, *rest), (*var, *vals), strict=True):
                    x[i] = j
                line.append(choices[tuple(x)])
            assert max(s for s, _ in line) == 2
            triple += 1
            if 0 in rest:
                a = vals[rest.index(0)]
                if a:
                    assert (2, a) in line
                    checks += 1
    assert comparisons == 5**6 and triple == 540 and checks == 180
    print('Six-block relaxation, ordered pairs, changes, triples, forced-name checks',
          Counter(choices.values()), comparisons, changes, triple, checks)
    return choices


def pair_panels(k, names, ranks):
    n = 6*k
    c = GateList(18*k)
    thresholds, panels = [], []
    for j in range(k):
        counts, starts = local_starts(c, list(range(18*j, 18*j+18)), PAIR, names, ranks)
        thresholds.extend(counts)
        panels.append((6, starts))
    c, out, opposite, plain = decode_panels(c, panels, thresholds)
    assert len(c.inversions) == c.ops.count(2) == (11*k-1).bit_length()
    path = list(worst_chain(PAIR, names, ranks))
    route = [(PAIR,)*k]
    for i in range(k):
        route.extend((0,)*i+(g,)+(PAIR,)*(k-i-1) for g in path[1:])
    assert len(route) == 1+c.inputs and not any(route[-1])
    rng = Random(20261213)
    samples = route + [tuple(rng.getrandbits(18) for _ in range(k)) for _ in range(512)]
    if k == 3:
        for x in escape():
            samples.append(tuple(MASK[x[j]] | (MASK[x[j+1]] << 9) for j in (0, 2, 4)))
    legal = host([3]*(2*k))

    def raw(s):
        return tuple(x >> shift & 511 for x in s for shift in (0, 9))

    inputs = [sum((s[i] >> j & 1) << q for q, s in enumerate(samples))
              for i in range(k) for j in range(18)]
    traces = c.evaluate(inputs, (1 << len(samples))-1)

    def read(wires, q):
        return sum((traces[p] >> q & 1) << j for j, p in enumerate(wires))

    reports = []
    for q, s in enumerate(samples):
        actual = read(out, q)
        expected = next((lift(n, 6*i, 6, names[x]) for i, x in enumerate(s) if names[x]), 0)
        assert actual == expected
        assert read(opposite, q) == ((1 << (2*n))-1-actual if actual else 0)
        if actual:
            assert actual.bit_count() == n+1
            gs = raw(s)
            assert all(legal(gs, i, j) for i, j in combinations(set_bits(actual), 2))
        reports.append(actual)
    starts = [i for i in range(len(route)) if reports[i] and (not i or reports[i-1] != reports[i])]
    assert len(starts) == len({read(c.inversions, i) for i in starts}) == 11*k
    print('Pairs, inputs, entries, signed, NOTs, tests, runs',
          k, c.inputs, plain, len(c.ops), len(c.inversions), len(samples), len(starts))
    last = starts[-1]
    native([(raw(route[i]), reports[i]) for i in (last-1, last)], side=n, permission=legal)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    stability()
    four()
    names, ranks = verified_pair()
    program, alone = assemble(names, ranks)
    faces(program, names, alone)
    for pairs in (2, 3):
        pair_panels(pairs, names, ranks)
