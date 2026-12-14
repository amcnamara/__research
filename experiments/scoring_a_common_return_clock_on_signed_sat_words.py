"""Recover a legal retained three-row restriction. Price every arc and sector.

The 239-site controls use four source masks with balanced opposite copies.
They expose a single retained check and a touching pair on the same clock.
They are small, repeated-scope controls outside the growing high-girth law.
"""

from collections import Counter, defaultdict
from itertools import product
from math import comb, pi, sqrt
from random import Random

import numpy as np

from certifying_a_common_clock_for_touching_sat_checks import HOT, COLD, clocks
from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import literal_score, transformed
from high_girth_tables_for_balanced_pivot_sources import ordinary_rows, optimal_word
from recovering_signed_five_row_paths import recover_printed_junctions
from shortened_currents_and_sampled_star_equations import near_square_sample
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word


N = 239
COPIES = 8
P = 246+6*COPIES
WEIGHTS = float(COLD), float(HOT)


def rates():
    bank = [(i, j, comb(15, i)*comb(15-i, j)*2**(15-i-j))
            for i in range(16) for j in range(16-i)]
    hist = [np.zeros(16, dtype=object) for _ in (0, 1)]
    for x, y, n in bank:
        for i, j, k in bank:
            hist[(x+y+i+j) % 2][min(x, i)+min(y, j)] += n*k
    assert all(sum(h) == 2**59 for h in hist)
    result = []
    for v in range(8):
        mass = np.array([1], dtype=object)
        for bit in (1, 2, 4):
            # Error 0 is odd literal parity. Complement symmetry makes
            # the counts conditional on a shared bit exactly half.
            mass = np.convolve(mass, hist[int(not (bit & v))])
        total = sum(mass)
        assert total == 2**177
        hit = sum(n*k for j, n in enumerate(mass) for i, k in enumerate(hist[0]+hist[1])
                  if 16*(COPIES*j+123*i) < 45*P)
        # Product count before identifying the common site doubles both
        # counts. Complementing a whole star pairs the two values of that bit.
        assert hit % 2 == 0
        assert 4724368*2**236 < 10**7*(hit//2) < 4724438*2**236
        result.append(hit/2**237)
    print('pass per unit sector', *result)
    return np.array(result)


def physical(kind):
    stars = []
    for start, repeat in ((1, COPIES), (61, COPIES), (120, COPIES), (180, 123)):
        for _ in range(repeat):
            for sign in (1, -1):
                stars.append((len(stars), [sign*j for j in range(start, start+60)]))
    rng = Random(525156+kind)
    packets = print_native(ordinary_rows(stars), kind)[2]
    hidden = transformed([r for packet in packets for r in packet], rng)[0]
    rows, result, mapping = recover_printed_junctions(hidden)
    assert result == kind and len(rows) == 30*P
    groups = defaultdict(list)
    for p, x, y in rows:
        groups[abs(p)].append((int(p < 0), x, y))
    sites = sorted({abs(x) for _, a, b in rows for x in (a, b)})
    assert len(sites) == N and len(groups) == P
    index = {v: i for i, v in enumerate(sites)}
    masks, signs, mates = [], [], defaultdict(set)
    for group in groups.values():
        sign = {abs(x): int(x < 0) for _, a, b in group for x in (a, b)}
        assert len(sign) == 60
        masks.append(sum(1 << index[x] for x in sign))
        signs.append(sign)
        for _, a, b in group:
            mates[abs(a)].add(abs(b))
            mates[abs(b)].add(abs(a))
    # Recover a gauge making every star uniformly signed. Compare both
    # banks as unordered sets of pairs, including the global copy counts.
    gauge = {}
    counts = Counter()
    shape = {}
    for mask, sign, group in zip(masks, signs, groups.values(), strict=True):
        polarity = {gauge[v]^t for v, t in sign.items() if v in gauge}
        assert len(polarity) <= 1
        p = next(iter(polarity), 0)
        counts[mask, p] += 1
        gauge.update({v: p^t for v, t in sign.items()})
        pair = frozenset(frozenset(frozenset((abs(x), abs(y))) for i, x, y in group if i == j)
                         for j in (0, 1))
        assert shape.setdefault(mask, pair) == pair and all(len(bank) == 15 for bank in pair)
    ranks = Counter(masks)
    assert sorted(ranks.values()) == [2*COPIES]*3+[246]
    assert all(counts[q, 0] == counts[q, 1] for q in ranks)
    controls = [masks.index(q) for q in ranks if ranks[q] < 246]
    overlap = [masks[i].bit_count() for i in controls]
    assert overlap == [60]*3 and sorted((masks[i]&masks[j]).bit_count()
        for i, j in product(controls, repeat=2) if i < j) == [0, 0, 1]
    dummy = [j for j, q in enumerate(masks) if ranks[q] == 246]
    assert not any(masks[dummy[0]] & masks[j] for j in controls)

    class Tape:
        @staticmethod
        def sample(seq, size):
            draw = dummy+controls
            assert set(draw) <= set(seq) and len(set(draw)) == len(draw) == size
            return draw

    _, keep = near_square_sample(masks, N, Tape())
    assert keep == controls
    # No received target reversal in this control.
    for i in keep:
        assert sum(gauge[v]^t for v, t in signs[i].items()) % 2 == 0
    assignment = {}
    for v in sites:
        if v in assignment:
            continue
        assignment[v] = 0
        todo = [v]
        while todo:
            x = todo.pop()
            for y in mates[x]:
                if y not in assignment:
                    assignment[y] = 1-assignment[x]
                    todo.append(y)
                assert assignment[x]+assignment[y] == 1

    def price(bits):
        exterior = {i: bits[i]^gauge[i] for i in sites}
        old = optimal_word(rows, exterior)
        loss = literal_score(rows, old)
        word = _physical_word(hidden, rows, kind, mapping, old, loss)
        assert literal_score(hidden, word) == loss
        return loss

    zero, lost = price(assignment), price(dict.fromkeys(sites, 0))
    assert zero == 0 and lost == 15*P//2
    print('clauses, legal kept rows, complete losses', len(hidden), len(keep), zero, lost)


def system(weight, changes):
    x = np.arange(8)
    errors = np.array([int(i).bit_count() for i in x])
    mu = weight**errors
    p = np.zeros((8, 8))
    n = sum(changes.values())
    for flip, count in changes.items():
        if flip:
            p[x, x^flip] = count*mu[x^flip]/(2*n*(mu+mu[x^flip]))
    p[x, x] = 1-p.sum(axis=1)
    h = 2*n*(np.eye(8)-np.sqrt(p*p.T))
    e, f = np.linalg.eigh(h)
    assert abs(e[0]) < 1e-11 and min(e[1:]) > 1
    e[0] = 0
    start = np.sqrt(mu/mu.sum())*np.exp(1j*pi/4*errors)
    return p, h, e, f, start


def kraus(bath, t, n, unload):
    # All 60 untested sites have the same aggregate action as a hold
    # prior to unloading. Split them off for the actual row reflection.
    p, h, e, f, _ = bath
    d = 1-e/(2*n)
    theta = np.arccos(d[1:])
    ca = np.r_[1., np.cos(t*theta)]
    sb = np.r_[0., np.sin(t*theta)/np.sin(theta)]
    clean = (f*ca)@f.T
    # On the stationary line choose a=1,b=0 instead of 1-t,t.
    a, b = clean-(f*(d*sb))@f.T, (f*sb)@f.T
    ctl = np.sqrt(p.diagonal()-60/(4*n))[:, None]
    hold = ctl*(a+b)
    blocks = [hold, sqrt(60/(4*n))*(a+b)]
    amps = [ctl, np.full((8, 1), sqrt(60/(4*n)))]
    for mask in (1, 2, 4, 6):
        x = np.arange(8)
        w = x^mask
        amps.append(np.sqrt(p[x, w])[:, None])
        blocks.append(amps[-1]*a+np.sqrt(p[w, x])[:, None]*b[w])
    assert np.max(abs(sum(r*u for r, u in zip(amps, blocks))-clean)) < 1e-11
    if unload:
        blocks = [clean]+[r*(clean+hold)/(1+ctl)-u for r, u in zip(amps[1:], blocks[1:])]
    k = np.array(blocks)
    assert np.max(abs(sum(m.T@m for m in k)-np.eye(8))) < 1e-11
    return k


def finite(hot, schedule, pay):
    syst = [system(w, {1: 60, 2: 59, 4: 59, 6: 1, 0: 60}) for w in WEIGHTS]
    star = [system(w, {1: 59, 2: 59, 4: 59, 7: 1}) for w in WEIGHTS]
    v = u = syst[1][-1]
    init = np.outer(v, v.conj())
    direct = released = init
    chain = abs(v)**2
    pulses = []
    for j, s in enumerate(map(float, schedule)):
        i = hot ^ (j % 2)
        p, h, e, f, _ = syst[i]
        mu = (v.conj() @ h @ v).real/N
        t = round(2*N*s*sqrt(mu-mu*mu/4))
        pulses.append(t)
        v = f@(np.exp(1j*e*s)*(f.T@v))
        _, _, e3, f3, _ = star[i]
        u = f3@(np.exp(1j*e3*s)*(f3.T@u))
        direct, released = (sum(m@state@m.T for m in kraus(syst[i], t, N, flag))
                            for flag, state in enumerate((direct, released)))
        chain = chain@np.linalg.matrix_power(p, t)
    for state in (direct, released):
        assert abs(np.trace(state)-1) < 1e-9
    assert abs(chain.sum()-1) < 1e-7
    ground = syst[hot][3][:, 0]
    tri = star[hot][3][:, 0]
    miss = np.linalg.norm(v-ground*(ground@v))
    triple = np.linalg.norm(u-tri*(tri@u))
    assert miss < 1e-6 and .19 < triple < .21
    print('first hot, rotations, pair and triple misses', bool(hot), len(pulses), miss, triple)
    print('sum, max discrete, all-direction ground, reflected ground', sum(pulses), max(pulses),
          (ground@direct@ground).real, (ground@released@ground).real)
    print('pass stop, ordinary, direction, reflected', abs(syst[1][-1])**2@pay, chain@pay,
          np.diag(direct).real@pay, np.diag(released).real@pay)


if __name__ == '__main__':
    pay = rates()
    for k, timing in enumerate(clocks()):
        physical(bool(k))
        finite(k, timing, pay)
