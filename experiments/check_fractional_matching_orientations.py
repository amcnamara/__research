"""Physical orientation masses, absolute tree bounds, powered heat baths and rare exact correction."""

from fractions import Fraction as F
from itertools import combinations, product
from random import Random

from check_affine_physical_xor_path import literal_weight
from check_physical_gate_graph import body_fixture, holds
from check_xor_output_parity_path import small
from disjoint_xor_parity_blocks import host_bound
from fractional_matching_orientations import (
    PhysicalTiltedMatching, TiltedLaw, dyadic_weights, from_tilted_matching_clauses, horizon,
    power_coin, residual_cdf,
)
from interior_selector_marginal import IDENTITY, bridge, mul, private
from known_parent_xor_gas import BITS, DispersedRing, Group
from passive_packet_perfect_sample import coin
from physical_xor_parent_law import DecodedGateBody, ParentStage


def tree_controls():
    checked = 0
    for n in range(1, 6):
        edges = list(combinations(range(n), 2))
        count = 1 << len(edges)
        connected = [False]*count
        for graph in range(count):
            seen = {0}
            for _ in range(n):
                for j, (u, v) in enumerate(edges):
                    if (graph >> j) & 1 and (u in seen or v in seen):
                        seen.update((u, v))
            connected[graph] = len(seen) == n
        for graph in range(count):
            total = trees = 0
            sub = graph
            while True:
                if connected[sub]:
                    total += (-1)**sub.bit_count()
                    trees += sub.bit_count() == n-1
                if not sub:
                    break
                sub = (sub-1) & graph
            assert abs(total) <= trees
            checked += 1
    z = host_bound(1)
    zone = F(240, 2**96)+F(2016, 700*1024)
    assert z < F(1, 64) and zone < F(1, 320)
    assert F(8, 6)*2*zone/(1-8*z)+8*F(3, 5)**242/6 < F(1, 64)
    for lam, copies in product((F(1, 2**96), F(1, 2**128)), (2, 24)):
        p = (lam/(1+lam), 2*lam/(1+lam)**2)
        s0, s1 = [(1-(1-2*bit)**copies)/2 for bit in p]
        assert s0*(1-s0) <= s1*(1-s1) and 2/(1+lam) > 1 and (1+lam)/(1+lam**2) > 1
    return checked


def exact_sweep(weights, mass):
    count, free = len(weights), (len(weights)-1).bit_length()
    following = [F(0)]*count
    for i in range(free):
        mask = 1 << i
        for u in range(count):
            if u & mask:
                continue
            v = u | mask
            total = (mass[u]+mass[v])/(free*(weights[u]+weights[v]))
            following[u] += total*weights[u]
            following[v] += total*weights[v]
    return following


def cap_checks():
    alpha, survival, checked = F(2, 3), F(1), 0
    coefficient = alpha
    for k in range(1, 129):
        assert survival*alpha/k == coefficient
        survival *= 1-alpha/k
        coefficient *= (k-alpha)/(k+1)
        checked += 1
    # Direct all-three binary outcomes for a finite sequence of cap and input coins.
    for x in (F(1, 3), F(1, 2), F(2, 3), F(8, 27)):
        survival = F(1)
        returned = F(0)
        for k in range(1, 97):
            returned += survival*x
            survival *= (1-x)*(1-alpha/k)
        assert returned**3 <= x*x <= (returned+survival)**3
        checked += 1
    class StopAfterTwo:
        def __init__(self):
            self.values = iter((2, 0))
        def randrange(self, n):
            return next(self.values)
    assert not power_coin(lambda: False, StopAfterTwo())
    return checked


def finite_laws(rng):
    cases = ((100, 101, 99, 101), (21, 22, 21, 20, 21, 20, 22, 21))
    comparisons = forced = caps = 0
    for roots in cases:
        masses = [a**3 for a in roots]
        weights = [a*a for a in roots]
        q = [F(w, sum(weights)) for w in weights]
        p = [F(w, sum(masses)) for w in masses]
        optimum = F(sum(weights)**3, sum(masses)**2)
        assert sum((w/z)**2 for w, z in zip(p, q)) == optimum
        f = (len(roots)-1).bit_length()
        for start in ([F(1, len(roots))]*len(roots), [F(i == 0) for i in range(len(roots))]):
            law = start
            for _ in range(horizon(f, 4)):
                law = exact_sweep(weights, law)
            assert all(abs(a/b-1) <= F(1, 64) for a, b in zip(law, q))
            assert optimum <= sum((w/z)**2 for w, z in zip(p, law)) <= optimum*F(64, 63)**2
            comparisons += len(q)
        rare_bits, steps = 4, 17
        law = [F(1, len(roots))]*len(roots)
        for _ in range(steps):
            law = exact_sweep(weights, law)
        exact = [(1 << rare_bits)*b-((1 << rare_bits)-1)*a for a, b in zip(law, q)]
        assert min(exact) > 0 and sum(exact) == 1
        for bits in (4, 14, 27):
            approx, err = residual_cdf(masses, steps, rare_bits, bits)
            assert err <= F(1, 1 << (bits+2))
            for j, val in enumerate(approx):
                assert abs(val-sum(exact[:j+1])) <= err
                comparisons += 1
        calls = []
        def mass(word):
            calls.append(word)
            return masses[word]
        def ordinary(base, site, source_rng):
            other = base | (1 << site)
            return coin(F(masses[other], masses[base]+masses[other]), source_rng)
        law = TiltedLaw(f, 5, ordinary, lambda word, tolerance: F(masses[word])/(1+tolerance), mass)
        class Rare(Random):
            def getrandbits(self, k):
                if k == law.rare_bits and not calls:
                    return 0
                return super().getrandbits(k)
        answer = law.corrected_draw(*law.fiber({}), Rare(f))
        assert 0 <= answer < len(masses) and calls == list(range(len(masses)))
        forced += 1
        calls.clear()
        for pins in ({}, {0: 1}, dict.fromkeys(range(f), 0)):
            for draw in (lambda: law.draw_near(F(1, 5), rng, pins), lambda: law.draw_exact(rng, pins)):
                answer = draw()
                assert all(((answer >> i) & 1) == bit for i, bit in pins.items())
                caps += 1
        assert not calls
    return comparisons, forced, caps


def physical_fixture(k=4, pins=None):
    """An unsigned two-copy path, one selector and a literal exceptional spacer."""
    selector, cursor = k+2, k+3
    template, printed = small(2, {})
    reference = dict(zip(template.stage.base.letters, printed))
    groups, reads, names, rows, letters = [], [], [], [], []
    def append(group, parents, ids, native):
        g = len(groups)
        groups.append(group)
        reads.append(parents)
        names.append(ids)
        rows.extend(native)
        letters.extend((g, s) for s in range(len(native)))
    for i in range(k):
        for c in BITS:
            ids = tuple(range(cursor, cursor+5))
            cursor += 5
            rename = {1: i+1, 2: i+2, 3: selector} | dict(zip(template.work_ids[c], ids))
            native = [tuple(rename[abs(v)]*(1 if v > 0 else -1) for v in reference[c, s]) for s in range(21)]
            append(template.stage.base.groups[c], (i, i+1), ids, native)
    for i in range(k+1):
        append(Group("parent", (0,), ((),), (0,)), (i,), (), [(selector, -(i+1))])
    append(Group("reward", (0,), ((0,), (1,))), (), (cursor,), [(selector, -cursor)])
    append(Group("probe", (0,), ((),)), (), (), [(selector,)])
    ring = DispersedRing(1, groups, letters, 37, 3, F(2559, 2560), 1)
    stage = ParentStage(ring, reads, k+1, {0: 0, k: 1} if pins is None else pins)
    return DecodedGateBody(tuple(range(1, k+2)), (selector,), tuple(names), stage), rows


def literal_masses_for_words(body, flat, words):
    """Sum literal gate factors for the requested complete two-copy syndromes."""
    ring = body.stage.base
    k = len(body.parent_ids)-1
    pins = body.stage.pins
    free = tuple(i for i in range(k+1) if i not in pins)
    matrices = {(c, p, s): mul(private(c, p), [[v//3 for v in line] for line in bridge(ring.spacer, s)])
                for c, p, s in product(BITS, repeat=3)}
    def factor(j, bits):
        return matrices[holds(flat[j], bits), len(flat[j]) == 1, j == ring.demand_after]
    def sequence(items):
        value = IDENTITY
        for item in items:
            value = mul(value, item)
        return value
    def plus(a, b):
        return [[a[i][j]+b[i][j] for j in range(3)] for i in range(3)]
    weights = dict.fromkeys(words, 0)
    for b, *parents in product(BITS, repeat=1+len(free)):
        h = pins | dict(zip(free, parents))
        fixed = {v: h[i] for i, v in enumerate(body.parent_ids)} | {body.selector_ids[0]: b}
        copies = []
        for g in range(2*k):
            out, *gates = body.work_ids[g]
            begin = 21*g
            entries = []
            for bit in BITS:
                assigned = fixed | {out: bit}
                factors = [factor(begin, assigned)]
                for j, h in enumerate(gates):
                    start = begin+1+5*j
                    options = [sequence(factor(p, assigned | {h: v}) for p in range(start, start+5)) for v in BITS]
                    factors.append(plus(*options))
                entries.append(sequence(factors))
            copies.append(entries)
        edges = [[plus(mul(copies[j][0], copies[j+1][z]), mul(copies[j][1], copies[j+1][1 ^ z]))
                  for z in BITS] for j in range(0, 2*k, 2)]
        reward = body.work_ids[-2][0]
        start = 42*k
        reward_row = start+k+1
        tail = sequence([*(factor(j, fixed) for j in range(start, reward_row)),
                         plus(*(factor(reward_row, fixed | {reward: v}) for v in BITS)), factor(reward_row+1, fixed)])
        for w in weights:
            result = sequence([edge[(w >> i) & 1] for i, edge in enumerate(edges)]+[tail])
            weights[w] += sum(result[j][j] for j in range(3))
    return weights


def literal_masses(body, flat):
    masses = literal_masses_for_words(body, flat, range(1 << (len(body.parent_ids)-1)))
    return list(masses.values())


def physical_checks(rng):
    body, rows = physical_fixture()
    pairs = (((0, 1), (2, 3)), ((1, 2), (3, 4)))
    target = PhysicalTiltedMatching(body, pairs, 2)
    all_weights = literal_masses(body, rows)
    masses = [all_weights[u | ((3 ^ u) << 2)] for u in range(4)]
    assert len(set(masses)) == 4
    for u, w in enumerate(masses):
        low = target.score(u, F(1, 12))
        assert low <= w <= F(13, 12)*low
    tilt_weights = dyadic_weights(masses, F(1, 1 << 80))
    tilt = [F(w, sum(tilt_weights)) for w in tilt_weights]
    approx = [F(1, 4)]*4
    for _ in range(8):
        approx = exact_sweep(tilt_weights, approx)
    assert max(abs(a/q-1) for a, q in zip(approx, tilt)) < F(1, 1 << 45)
    for site in BITS:
        other = 1-site
        p0 = F(tilt_weights[1 << site], tilt_weights[0]+tilt_weights[1 << site])
        p1 = F(tilt_weights[3], tilt_weights[1 << other]+tilt_weights[3])
        assert abs(p1-p0) < F(1, 64)
    # Verify the rare-branch numerical evaluator at actual integer physical masses.
    residual, err = residual_cdf(masses, 12, 5, 56)
    assert err < F(1, 1 << 57)
    assert all(a < b for a, b in zip(residual, residual[1:]))
    draws, atoms = 0, 0
    for u in range(4):
        for site in BITS:
            assert target.ordinary_one(u & ~(1 << site), site, rng) in BITS
            assert (target.tilt.draw_exact(rng, {1-site: (u >> (1-site)) & 1}) ^ u) & (1 << (1-site)) == 0
            draws += 1
    for bin_of, error, repetitions in ((None, F(1, 2), 2), (lambda u: u & 1, F(1, 2), 2), (None, None, 1)):
        draw = target.prepare_sampler(bin_of=bin_of, relative_error=error)
        for _ in range(repetitions):
            bits, colors = draw(rng)
            work = tuple(tuple(bits[v] for v in ids) for ids in body.work_ids)
            edge = [work[2*j][0] ^ work[2*j+1][0] for j in range(4)]
            left, right = edge[0]+2*edge[1], 3 ^ (edge[2]+2*edge[3])
            if bin_of:
                assert bin_of(left) == bin_of(right)
            st = target.individual(left, right)
            parents = tuple(bits[v] for v in body.parent_ids)
            state = (bits[6],), work, colors
            assert st.allowed(work) and st.atom_weight(parents, state) == literal_weight(rows, st.base, bits, colors)
            atoms += 1
    return len(all_weights), draws, atoms


def printed_layout():
    edges = [(j, j+1) for j in range(4) for _ in range(24)]
    rows, _, parents = body_fixture(5, edges, None, 1, 1, 13843)
    physical = [tuple(reversed(parents[i:i+2])) for i in range(4)]
    target = from_tilted_matching_clauses(rows, 2, 31, [(physical[1], physical[3]), (physical[0], physical[2])])
    assert len(target.matched.edge_groups) == 2 and len(target.body.parent_ids) == 5
    for u, v in product(range(4), repeat=2):
        st = target.individual(u, v)
        assert len(st.syndromes) == 4 and len(st.edge_groups) == 4
        assert sum(st.syndromes.values()) == u.bit_count()+2-v.bit_count()
    return len(rows), len(target.body.stage.base.ports)


def main():
    rng = Random(53410)
    print("All incompatibility graphs through five nodes:", tree_controls(), flush=True)
    print("Rational power-cap identities and intervals:", cap_checks(), flush=True)
    print("Exact endpoint/residual probabilities, forced corrections and pinned draws:", finite_laws(rng), flush=True)
    print("Named private rows and native host vertices:", printed_layout(), flush=True)
    print("Literal syndrome masses, physical pinned updates and complete atom comparisons:", physical_checks(rng), flush=True)


if __name__ == "__main__":
    main()
