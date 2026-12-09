"""Exact degree endpoints, dependent-neighbor controls and literal one-shore SAT words."""

from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
from hashlib import file_digest
from itertools import product
from pathlib import Path
from random import Random
from struct import iter_unpack
from sys import argv
from tempfile import TemporaryDirectory

import networkx as nx

from bank_conflicts_on_received_numbered_sat_stars import fit_bank_conflicts, pooled_trials
from check_gaussian_witnesses_on_signed_ordinary_triples import asin_small, atan_small, sqrt_bounds
from check_packed_numbered_words_on_physical_sat_conflicts import write_native
from choosing_pivot_polarities_before_exterior_pairs import named_two_sat, odd_literal_word
from critical_bias_of_independent_exterior_components import bank_cost, majority_coefficient
from high_girth_tables_for_balanced_pivot_sources import ordinary_rows
from matching_individual_pairs_on_linear_signed_sat_stars import CoupledLoss
from matching_projected_tables_on_numbered_sat_squares import matched_numbered_pair
from numbering_and_sibling_pairs_on_both_native_sat_printers import opposite_first_exterior
from one_shore_majorities_on_numbered_sat_stars import ShoreMajority, majority_numbered_pair, priced_banks
from packed_numbered_words_on_physical_sat_conflicts import PackedNative


def endpoint_checks():
    scale = 10**18
    def price_floor(lo, hi):
        lo = F((lo*scale).__floor__(), scale)
        hi = F((hi*scale).__ceil__(), scale)
        return tuple((10**13*(bank_cost((p,)*15, (p,)*15)-F(45,16))).__floor__() for p in (lo,hi))

    a, b = atan_small(F(1,5)), atan_small(F(1,239))
    pi_lo, pi_hi = 16*a[0]-4*b[1], 16*a[1]-4*b[0]
    for d in (222594, 222595, 262144):
        low, high = sqrt_bounds(d)
        lo = F(1,4) - asin_small(1/low)[1]/(2*pi_lo)
        hi = F(1,4) - asin_small(1/high)[0]/(2*pi_hi)
        costs = price_floor(lo, hi)
        assert costs[0] == costs[1] and (costs[0] < 0) == (d <= 222594)
        print('Gaussian endpoint', d, costs[0], flush=True)
    for d in (262144, 349650, 349652):
        p = (1-majority_coefficient(d))/4
        costs = price_floor(p, p)
        assert costs[0] == costs[1] and (costs[0] < 0) == (d <= 349650)
        print('Majority endpoint', d, costs[0], flush=True)


def local_checks():
    count = 0
    for d in range(1, 9):
        p = (1-majority_coefficient(d))/4
        for signs in product((0,1), repeat=d):
            hits = 0
            for roots in product((0,1), repeat=d):
                votes = [r^s for r, s in zip(roots, signs)]
                for tie in (0,1):
                    out = int(2*sum(votes)>d) if 2*sum(votes)!=d else tie
                    # Relative to the requested parity, count one of the two failure corners.
                    hits += (roots[0] == 0 and out != signs[0])
                    count += 1
            assert F(hits, 2**(d+1)) == p
    # Two selected edges of K2,2 have disjoint endpoints and overlapping vote roots.
    joint = [0]*4
    for u, v, tie1, tie2 in product((0,1), repeat=4):
        y, z = (1-u, 1-u) if u == v else (tie1, tie2)
        joint[int(not (u or y)) + 2*int(not (v or z))] += 1
    assert joint == [12,2,2,0]
    rows = []
    for s, first in enumerate((((1,3),(2,4)),((1,4),(2,3)))):
        edges = list(first) + [(5+56*s+2*i, 6+56*s+2*i) for i in range(28)]
        rows.extend(((200+s)*(1 if i<15 else -1),a,b) for i,(a,b) in enumerate(edges))
    try:
        ShoreMajority(rows)
    except ValueError as error:
        assert 'overlapping' in str(error)
    else:
        raise AssertionError('accepted colliding rows in both orientations')
    # A right-only collision in a connected four-edge path leaves the opposite direction valid.
    # Attach the two central links to different pivots to retain sixty names at every star.
    nrows = []
    for i, pairs in enumerate((((1,4),(2,5)),((3,4),),((3,5),),((6,7),))):
        pads = [(10+60*i+2*h,11+60*i+2*h) for h in range(30-len(pairs))]
        nrows.extend(((300+i)*(1 if j<15 else -1),a,b) for j,(a,b) in enumerate([*pairs,*pads]))
    checked = ShoreMajority(nrows)
    assert {4,5} <= checked.left
    partials = 0
    for banks in checked.stars.values():
        for arm in banks:
            for row in arm:
                u, left_false, v, right_false = row
                if u not in (4,5) or v != 3:
                    continue
                seeds = [a for a,_ in checked.votes[v]]+[v]
                for statuses in product((None,0,1),repeat=len(seeds)):
                    pins = {a:z for a,z in zip(seeds,statuses) if z is not None}
                    free = [a for a in seeds if a not in pins]
                    for flip in (0,1):
                        hits = 0
                        for coins in product((0,1),repeat=len(free)):
                            draw = pins|dict(zip(free,coins))
                            tally = sum(2*(draw[a]^d)-1 for a,d in checked.votes[v])
                            y = int(tally>0) if tally else draw[v]
                            hits += ((draw[u]^flip)==left_false and (y^flip)==right_false)
                        assert F(hits,2**len(free))==checked.row_probability(row,pins,flip)
                        partials += 1
    assert partials == 108
    rng = Random(197)
    for _ in range(128):
        banks = [tuple(F(rng.randrange(33),32) for _ in range(15)) for _ in (0,1)]
        assert priced_banks(banks) == bank_cost(*banks)
    _,costs,mean,exposure = checked.fill(balanced=True)
    assert 2*sum(max(0,c-mean)**2 for c in costs) <= exposure
    print('Signed bit and tie choices', count, 'colliding table', joint, 'pinned probabilities', partials, flush=True)


def forced_cells():
    forced = {}
    def force(j, left, right, x, y):
        forced[right-left, left, j] = (x, y)
    # For every assignment to the two left bits, its two rows force opposite right bits.
    for j, start in ((0,0),(15,2)):
        for h, (x,z) in enumerate(product((0,1), repeat=2)):
            right = start+1+h
            force(j, start, right, x, 0)
            force(j, start+1, right, z, 1)
    # A second copy of the first rectangle makes the sum of its eight odd equations false.
    rectangle = [(b, c) for b in (0,1) for c in (1,2)]
    first_parity = sum(sum(forced[c-b,b,0]) for b,c in rectangle) % 2
    for i, (b,c) in enumerate(rectangle):
        force(1,b,c,0, int(i == 0) ^ (first_parity if i == 0 else 0))
    forced[0,0,5] = (0,0)
    forced[1,0,5] = (1,1)
    return forced


def signed_bank(q, degree, a, b, bank, marks):
    dirty = b//2 % 2
    rng = Random(((q*degree+a)*q+b)*2+bank)
    order = list(range(15*bank,15*bank+15))
    rng.shuffle(order)
    choices = {}
    for j in order:
        i = j*q+b
        k = (i+a) % (30*q)
        plant = (j%2, (k//q//2)%2)
        options = [(0,0),(1,1),(0,1),(1,0)]
        rng.shuffle(options)
        if (a,b,j) in marks:
            options = [marks[a,b,j]]
        choices[j] = [pair for pair in options if bank == dirty or pair != plant]

    @lru_cache(None)
    def fit(index, positive, negative):
        if min(positive, negative) < 0 or positive+negative > 15-index:
            return None
        if index == 15:
            return ()
        for signs in choices[order[index]]:
            tail = fit(index+1, positive-(signs==(0,0)), negative-(signs==(1,1)))
            if tail is not None:
                return (signs,)+tail
        return None

    signs = fit(0, 4, 4)
    if signs is None:
        raise ArithmeticError('failed the constant-size sign completion')
    return dict(zip(order, signs))


def source(q=12, degree=6):
    if q < 2*degree or degree < 5 or q*degree % 2:
        raise ValueError('expected q >= 2D, D >= 5 and an even number of pivots')
    n = 30*q
    marks = forced_cells()
    frames = []
    for b, a in product(range(q), range(degree)):
        signs = signed_bank(q,degree,a,b,0,marks) | signed_bank(q,degree,a,b,1,marks)
        slots = []
        for j in range(30):
            i = b+j*q
            k = (i+a)%n
            x, y = signs[j]
            slots.extend(((1+i)*(-1)**x, (1+n+k)*(-1)**y))
        frames.append((len(frames), tuple(slots)))
    return ordinary_rows(frames)


def score_received(path, *, constant_per_pivot=4, expected=None):
    wire = PackedNative(path)
    raw = wire.raw
    rows = tuple(iter_unpack('<iii', wire.rows))
    assert opposite_first_exterior(raw)
    assert odd_literal_word(raw.rows) is None
    sites = {abs(v) for _,a,b in raw.rows for v in (a,b)}
    for side in (0,1):
        assert named_two_sat(sites, [(a,b) for p,a,b in raw.rows if (p<0)==side]) is None
    model = ShoreMajority(raw.rows)
    assert nx.is_connected(model.graph) and nx.is_bipartite(model.graph)
    banks, hosts = [], defaultdict(list)
    groups = {s.pivot: raw.rows[30*i:30*i+30] for i,s in enumerate(raw.stars)}
    for i, star in enumerate(groups.values()):
        banks.append([[(a,b) for p,a,b in star if (p<0)==side] for side in (0,1)])
        for _,a,b in star:
            hosts[abs(a)].append(i)
            hosts[abs(b)].append(i)
    measured = {}
    def rescore(label, exterior):
        outputs = [wire.word(exterior, flip) for flip in (0,1)]
        actual = tuple(word.score(wire.rows) for word,_ in outputs)
        assert actual == tuple(cost for _,cost in outputs)
        measured[label] = actual

    def normal_words(label, words, predicted):
        actual = tuple(sum(all(word[abs(v)] == (v<0) for v in row) for row in rows)
                       for word in words)
        assert actual == tuple(predicted)
        measured[label] = actual

    outputs, mean, exposure = majority_numbered_pair(rows)
    normal_words('conditional majority', [w for w,_ in outputs], (c for _,c in outputs))
    d = max(dict(model.graph.degree).values())
    p = (1-majority_coefficient(d))/4
    assert mean == len(raw.stars)*bank_cost((p,)*15,(p,)*15)
    rng = Random(8123)
    normals = {u: rng.gauss(0,1) for u in sorted(model.left)}
    bits = {u:int(z>0) for u,z in normals.items()}
    for v, votes in model.votes.items():
        bits[v] = int(sum((-1)**parity * normals[u] for u,parity in votes)>0)
    rescore('fresh signed Gaussian', bits)
    pins = {v: rng.randrange(2) for v in model.seeds}
    rescore('fresh signed majority', model.exterior(pins))
    rescore('unsigned bipartition', {v:int(v in model.left) for v in sites})
    for reverse in (False, True):
        independent = CoupledLoss(banks, hosts, {})
        if reverse:
            independent.roots.reverse()
        bits, scores, _, _ = independent.fill(False)
        rescore('reverse independent' if reverse else 'independent', bits)
        assert scores == list(measured.values())[-1]
    zeros = dict.fromkeys(sites,0)
    rescore('constant', zeros)
    length, coordinates, factors = next(iter(pooled_trials(raw,groups)))
    assert length == 1
    fit = fit_bank_conflicts(factors)
    bits = {v:fit.word[coordinates[v][0]]^coordinates[v][1] for v in sites} if fit.word else zeros
    rescore('bank',bits)
    if (max(measured['constant']),sum(measured['constant'])) < (max(measured['bank']),sum(measured['bank'])):
        measured['bank'] = measured['constant']
    old = matched_numbered_pair(rows,4)
    normal_words('full signed fork',old.words,old.costs)
    assert old.method == 'constant exterior'
    assert measured['full signed fork'] == (int(constant_per_pivot*len(raw.stars)),)*2
    if expected is not None:
        assert measured == expected
    assert max(measured['conditional majority'])*16 < 45*len(raw.stars)
    with path.open('rb') as stream:
        digest = file_digest(stream,'sha256').hexdigest()
    print(path.name, digest, len(rows), 'prices', measured, 'mean', float(mean),
          'exposure', exposure, flush=True)
    return measured


def native(folder):
    expected = {'conditional majority':(49,48), 'fresh signed Gaussian':(134,150),
                'fresh signed majority':(128,126), 'unsigned bipartition':(213,214),
                'independent':(61,61), 'reverse independent':(73,60),
                'constant':(288,288), 'bank':(159,139), 'full signed fork':(288,288)}
    raw = source()
    scores = []
    for decorated in (False, True):
        path = folder/('shore-decorated.rows' if decorated else 'shore-bare.rows')
        write_native(path, raw, decorated)
        scores.append(score_received(path,expected=expected))
    assert scores[0] == scores[1]


if __name__ == '__main__':
    local_checks()
    endpoint_checks()
    if len(argv)>1:
        native(Path(argv[1]))
    else:
        with TemporaryDirectory() as folder:
            native(Path(folder))
