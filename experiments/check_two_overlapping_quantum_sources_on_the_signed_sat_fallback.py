"""Two noncommuting four-site measurements on overlapping pivots of the actual fallback."""

from fractions import Fraction as F
from functools import cache
from itertools import product
from math import prod
from pathlib import Path
from random import Random
from struct import iter_unpack
from tempfile import TemporaryDirectory

import numpy as np

from check_colliding_pivot_seeds_and_signed_native_rows import score_original
from check_packed_numbered_words_on_physical_sat_conflicts import write_native
from check_sources_shared_by_all_sites_of_a_signed_sat_pivot import signed_fallback, star_incidence
from packed_numbered_words_on_physical_sat_conflicts import PackedNative


def four_site_laws():
    unit = np.eye(2, dtype=object)
    x = np.array([[0,1],[1,0]],dtype=object)
    z = np.diag([1,-1]).astype(object)
    previous = F(3,5)*np.kron(x,unit)
    increment = F(4,5)*np.kron(z,x)
    spin = previous + increment
    whole = np.eye(4,dtype=object)
    assert np.array_equal(spin@spin,whole)
    assert np.any(previous@increment != increment@previous)
    projectors = [(whole + sign*spin)*F(1,2) for sign in (1,-1)]
    tables = []
    for sector in (0,1):
        table = {}
        for bits in product((0,1),repeat=4):
            atom = sum(F((-1)**(sector*((a%2)+(b%2))),4) * prod(projectors[y][a,b] for y in bits)
                       for a,b in product(range(4), repeat=2))
            correlation = F(81+(-1)**sector*256,625)
            assert atom == (1+(-1)**sum(bits)*correlation)/16
            table[bits] = atom
        assert sum(table.values()) == 1
        tables.append(table)
    return tables


def received_sites(stars):
    first = min(stars)
    roster = {p: {abs(v) for _,a,b in rows for v in (a,b)} for p,rows in stars.items()}
    other = max((p for p in stars if p!=first),key=lambda p:(len(roster[first] & roster[p]),-p))
    shared = roster[first] & roster[other]
    rows = [next(row for row in stars[first] if (row[0]<0)==sign and
                 abs(row[1]) in shared and abs(row[2]) in shared) for sign in (False,True)]
    group = tuple(x for _,a,b in rows for x in (a,b))
    assert len(shared) == 59 and len({abs(v) for v in group}) == 4
    return first, other, group


@cache
def tails(rates):
    distribution = [1]
    for rate in rates:
        nxt = [0]*(len(distribution)+1)
        for i, n in enumerate(distribution):
            nxt[i] += (4-rate)*n
            nxt[i+1] += rate*n
        distribution = nxt
    return tuple(sum(distribution[k:]) for k in range(1,len(distribution)))


def conditional(pivot, bits):
    banks = [[],[]]
    for p, a, b in pivot:
        rate = prod(1 if abs(v) not in bits else 2*int(bits[abs(v)] == (v<0)) for v in (a,b))
        banks[int(p<0)].append(rate)
    a, b = [tails(tuple(sorted(bank))) for bank in banks]
    return F(sum(u*v for u,v in zip(a,b,strict=True)),4**30)


def prices(stars, group, tables):
    words = {key:{abs(v):b^(v<0) for v,b in zip(group,key,strict=True)} for key in tables[0]}
    base = F(405989817103029675,2**57)
    by_pivot = {}
    for p,rows in stars.items():
        roster = {abs(v) for _,a,b in rows for v in (a,b)}
        if all(abs(v) in roster for v in group):
            conditioned = {key:conditional(rows,bits) for key,bits in words.items()}
            assert sum(conditioned.values())/16 == base
            by_pivot[p] = sum((-1)**sum(bits)*z for bits,z in conditioned.items())/16
            for sector, law in enumerate(tables):
                actual = sum(law[key]*conditioned[key] for key in law)
                assert actual == base + F(81+(-1)**sector*256,625)*by_pivot[p]
        else:
            by_pivot[p] = F(0)
    return base*len(stars), by_pivot


def coupled_tape(sites, group, seed):
    rng = Random(seed)
    word = {v:rng.randrange(2) for v in sorted(sites)}
    mark = rng.randrange(1250)
    outputs = []
    for sector in (0,1):
        want = int(mark >= 625+81+(-1)**sector*256)
        old = sum(word[abs(v)]^(v<0) for v in group) % 2
        revised = dict(word)
        revised[abs(group[-1])] ^= old^want
        outputs.append(revised)
    return outputs


def run():
    tables = four_site_laws()
    source = signed_fallback(60)
    with TemporaryDirectory() as folder:
        results = []
        for decorated in (False,True):
            path = Path(folder)/f'fallback-{int(decorated)}.i32'
            digest = write_native(path,source,decorated)
            wire = PackedNative(path)
            vertices = {abs(x) for row in iter_unpack('<iii',path.read_bytes()) for x in row}
            stars, sites = star_incidence(wire.raw.rows)
            p,q,group = received_sites(stars)
            base, coefficients = prices(stars,group,tables)
            assert coefficients[p] == F(1564232384641751, 144115188075855872)
            total = sum(coefficients.values())
            assert total == F(2073733114909189, 144115188075855872)
            assert sum(w != 0 for w in coefficients.values()) == 29
            outcomes = coupled_tape(sites,group,10)
            assert {v for v in sites if outcomes[0][v] != outcomes[1][v]} == {abs(group[-1])}
            scores = [score_original(path,wire,vertices,word) for word in outcomes]
            assert scores == [(338,334), (346,340)]
            assert min(scores[0]) < F(45*len(stars),16) < min(scores[1])
            results.append((p,q,group,total,scores))
            print('Raw input, digest, pivot sources, four signed sites and whole-score coefficient',
                  'decorated' if decorated else 'bare',digest,p,q,group,total,flush=True)
            print('Nonzero pivots, split and two true means, full word scores and clause evaluations',
                  sum(x!=0 for x in coefficients.values()),float(base),
                  [float(base+F(81+(-1)**s*256,625)*total) for s in (0,1)],scores,4*len(wire.rows),flush=True)
        assert results[0] == results[1]


if __name__ == '__main__':
    run()
