"""Body weight, adaptive source certificates and edit radii on the positive two-round path."""

from fractions import Fraction as F
from itertools import product
from random import Random

from check_affine_physical_xor_path import literal_syndrome_masses, scattered
from check_affine_xor_path_evidence import direct_loss
from soft_matching_expander_first_edge import Encoder, distance, guard, make_cloud
from soft_matching_first_path_parity import sources
from two_positive_rounds_on_expander_copies import signed_clouds, split_cloud


def set_pattern(word, sites, pattern):
    for j, site in enumerate(sites):
        word[site] = pattern >> j & 1


def hard_word(tables, size, rng=None):
    word = bytearray(size)
    for sites, choices in tables:
        choice = min(choices, key=int.bit_count) if rng is None else rng.choice(choices)
        set_pattern(word, sites, choice)
    return word


def raise_to_count(word, stop, threshold):
    changed = 0
    missing = max(0, threshold-sum(word[:stop]))
    for i in range(stop):
        if changed == missing:
            break
        if not word[i]:
            word[i] = 1
            changed += 1
    assert changed == missing
    return changed


def printed_tests(rng):
    results = []
    for groups, no in product((4, 8, 12), (False, True)):
        old = sources(groups, no)
        clauses, switch = guard(old)
        enc = Encoder(clauses)
        t = len(clauses)
        body = [(sites, patterns) for sites, patterns in enc.tables if sites[0] < enc.padding]
        assert all(max(sites) < enc.padding for sites, _ in body)
        assert sorted(i for sites, _ in body for i in sites) == list(range(enc.padding))
        aff = hard_word(enc.tables, enc.length)
        enc.check_tables(aff)
        j_aff = sum(aff[:enc.padding])
        clouds = signed_clouds(enc)
        e = sum(len(g.edges) for g in enc.clouds.values())
        n_bags = sum(len(g.bags) for g in enc.clouds.values())
        n_vertices = sum(g.size for g in enc.clouds.values())
        assert e-n_vertices == 4*n_bags and n_bags >= 3*t
        local_min = 0
        for var, cloud in clouds.items():
            cost = 0
            for bag in cloud.bags:
                ones = sum(cloud.offsets[i] for i in bag)
                cost += min(ones, len(bag)-ones)
            local_min += cost
            if var > switch:
                assert len(enc.clouds[var].edges) == 50 and cost == 25
            if var == switch:
                d = len(enc.occurrences[var])
                assert len(enc.clouds[var].edges)-cost >= 6*d-1
        assert j_aff == 4*t+local_min <= e-8*t
        threshold = e+(35*t+1)//2
        radius = e+17*t-j_aff
        assert radius >= 25*t and threshold-j_aff-radius == (t+1)//2
        assert 10*radius >= enc.length
        # Literal hybrid layers keep an arbitrary subset of affine tables, then all
        # matching pairs disjoint from them. Missing sites are free unary blocks.
        for _ in range(9):
            hybrid = [(sites, choices) for sites, choices in body if rng.randrange(2)]
            covered = {s for sites, _ in hybrid for s in sites}
            for i in range(0, enc.padding, 2):
                if i not in covered and i+1 not in covered:
                    hybrid.append(((i, i+1), (0, 3)))
                    covered.update((i, i+1))
            hybrid.extend(((i,), (0, 1)) for i in range(enc.padding) if i not in covered)
            assert sorted(i for scope, _ in hybrid for i in scope) == list(range(enc.padding))
            assert sum(hard_word(hybrid, enc.padding)) <= j_aff
        co = {v: rng.randrange(2) for v in enc.clouds}
        phases = {v: [co[v]]*c.size for v, c in enc.clouds.items()}
        pad = [(0, 0)]*((enc.length-enc.padding)//4)
        witness = enc.word(phases, [0]*t, pad)
        assert sum(witness[:enc.padding]) == e+18*t+24*direct_loss(clauses, co) >= threshold
        for trial in range(8):
            start = aff.copy() if not trial else hard_word(enc.tables, enc.length, rng)
            enc.check_tables(start)
            if trial % 2:
                start[enc.padding:] = bytes(rng.randrange(2) for _ in range(enc.length-enc.padding))
            raised = start.copy()
            edits = raise_to_count(raised, enc.padding, threshold)
            assert sum(raised[:enc.padding]) >= threshold and raised[enc.padding:] == start[enc.padding:]
            assert distance(raised, start) == edits <= threshold-j_aff
            if not trial:
                assert edits == threshold-j_aff and edits > radius
        results.append((len(old), no, t, e, j_aff, radius, threshold-j_aff))
    return results


def block_checks():
    q, scale = F(1, 2**89), 2**64
    checked = 0
    for size in (1, 2, 3):
        patterns = range(1 << size)
        for allowed in range(1, 1 << len(patterns)):
            minimum = min(z.bit_count() for z in patterns if allowed >> z & 1)
            for outside in (0, F(1, 6), 1, None):
                weights = []
                for z in patterns:
                    penalty = F((3*z+1) % 8, 7) if outside is None else outside
                    weights.append(q**z.bit_count()*(1 if allowed >> z & 1 else penalty))
                moment = sum(w*scale**max(0, z.bit_count()-minimum) for z, w in enumerate(weights))
                assert moment <= sum(weights)*(1+len(patterns)*q*scale)
                checked += 1
    assert F(6, 48)-F(2*349, 2**14) > F(1, 13)
    assert F(2*342*8, 2**25) < F(1, 1000)
    assert 32-F(342, 200)-F(1, 1000) > 30
    return checked


def switch_polarities():
    for r in range(1, 33):
        d = 35*r
        original = make_cloud(d)
        cloud = split_cloud(original, d, [(i, 0) for i in range(d)])
        worst = 0
        for bag in cloud.bags:
            if any(i >= cloud.terminal for i in bag):
                worst += 1
            else:
                ones = sum(cloud.offsets[i] for i in bag)
                worst += min(ones, len(bag)-ones)
        assert len(original.edges)-worst >= 6*d-1
        assert 2239*r-1 >= 2223*r


def normalized(weights):
    total = sum(weights)
    return [F(w, total) for w in weights]


def physical_event_checks():
    # These eight masses are literal physical sums, including released parents and colors.
    body, rows, pieces = scattered()
    raw = literal_syndrome_masses(body, rows, pieces)
    checked = 0
    for eta in (F(1, 3), F(2, 11)):
        a = [eta**int(z.bit_count() % 2 == 0) for z in range(8)]
        m = [eta**((z ^ (z >> 1)) & 1) for z in range(8)]
        target = normalized([w*x*y for w, x, y in zip(raw, a, m)])
        single = [normalized([w*x for w, x in zip(raw, factors)]) for factors in (a, m)]
        mixture = [(3*x+2*y)/5 for x, y in zip(*single)]
        for source in [*single, mixture]:
            blend = [(3*q+p)/4 for p, q in zip(target, source)]
            assert sum(q*q/s for q, s in zip(source, blend)) <= F(4, 3)
            assert sum(p*p/s for p, s in zip(target, blend)) <= 4
            moment = sum(p*p/q for p, q in zip(target, source))
            overlap = sum(min(p, q) for p, q in zip(target, source))
            for event in range(1, 256):
                p = sum(x for z, x in enumerate(target) if event >> z & 1)
                q = sum(x for z, x in enumerate(source) if event >> z & 1)
                assert moment >= p*p/q and overlap <= 1-p+q
                checked += 1
    return checked


if __name__ == "__main__":
    switch_polarities()
    print(f"{block_checks()} block excess moments and all three exponential rates checked.")
    for result in printed_tests(Random(447190)):
        print("m, NO, t, cloud edges, affine minimum, permitted edits, edits from minimum to event:", *result)
    print(f"{physical_event_checks()} full-support moment and overlap inequalities on literal parity masses.")
