"""A sharp one-report cap and an exact translated preparation on a switch.

Each input to prepare() consists of signed clauses, with site 1 queried.
The direct control receives the same public rows. No generator data is read.
"""
from collections import Counter
from itertools import combinations, product
from math import sqrt
from random import Random

import numpy as np

from check_binary_pin_degree_on_a_fixed_prime_thirteen_host import graph
from original_clause_interference import bad_row, report
from the_full_attempt_in_a_cubic_collision_walk import grover_probability
from visible_clauses_on_two_fixed_demand_matrices import (
    Public, capacity, clean, forced, reduce_rows,
)

BASE = (8 + 3 * sqrt(7)) / 16
H = np.array([[1., 1.], [1., -1.]]) / sqrt(2)


def emit(r, sign):
    """r pigeons with three cyclic choices on r-1 holes, plus degree-two sites."""
    assert r >= 4
    z, u, v = 4*r + 2, 4*r + 3, 4*r + 4
    n = v + r
    cells = [(i, i+1, i+2) for i in range(2, 3*r+2, 3)]
    rows = [tuple(-x if b else x for x, b in zip((z,u,v), t))
            for t in product((0,1), repeat=3) if any(t)]
    holes = [[] for _ in range(r-1)]
    for i, (a,b,c) in enumerate(cells):
        y = 3*r + 2 + i
        rows.extend([(-1,a,y), (-y,b,c), (-y,1,z), (-y,-a,z)])
        for j, x in enumerate((a,b,c)):
            rows.append((-x,1,z))
            holes[(i+j) % (r-1)].append(x)
    for group in cells + holes:
        rows.extend((-x,-y,z) for x,y in combinations(group,2))
    if r == 4:
        # Match the archived order within each hole as well.
        holes = list(zip(*cells))
        rows = rows[:-18] + [(-x,-y,z) for group in holes for x,y in combinations(group,2)]
        assert rows == graph()[0]
    for i, (a,b,c) in enumerate(cells):
        y, l = 3*r + 2 + i, v + 1 + i
        rows.extend([(a,b,l), (-c,y,-l)])
    rng = Random(7144 + r)
    labels = list(range(2,n+1))
    rng.shuffle(labels)
    names = [0, 1, *labels]
    phases = [0, 1-2*sign, *(rng.choice([-1,1]) for _ in labels)]

    def signed(t):
        return (1 if t > 0 else -1) * phases[abs(t)] * names[abs(t)]

    rows = [tuple(signed(t) for t in rng.sample(c,3)) for c in rows]
    rng.shuffle(rows)
    return tuple(rows)


def unit_solution(rows, pin):
    data = reduce_rows([clean(c) for c in rows], {1:pin})
    if data is None:
        return None
    residual, word = data
    if residual:
        assert capacity(residual)
        return None
    return word


def recover(rows):
    counts = Counter(abs(t) for c in rows for t in c)
    leaves = sorted(i for i in counts if counts[i] == 2)
    bare = [c for c in rows if all(counts[abs(t)] != 2 for t in c)]
    word, = (x for p in (0,1) if (x := unit_solution(bare,p)) is not None)
    assert set(counts) == set(word) | set(leaves)
    used = set()
    blocks = []
    for l in leaves:
        def triggered(c):
            return all(word[abs(t)] == int(t < 0) for t in c if abs(t) != l)
        pair = sorted([c for c in rows if l in c or -l in c],
                      key=triggered, reverse=True)
        assert list(map(triggered,pair)) == [True,False]
        assert (l in pair[0]) != (l in pair[1])
        controls = tuple(abs(t) for c in pair for t in c if abs(t) != l)
        assert len(set(controls)) == 4 and used.isdisjoint(controls)
        used.update(controls)
        blocks.append((l,controls,pair))
    return word, blocks


def indexed(axes, rows):
    return [bad_row([axes.index(abs(t)) for t in c], [int(t<0) for t in c])
            for c in rows]


def target_map(active, mode, target, shifted):
    """Map a uniform trigger class to a single computational label."""
    state = np.array([int(on == mode) for on in active], dtype=float)
    state /= np.linalg.norm(state)
    eye = np.eye(16)
    if shifted:
        # Bit 1 is the untouched second control in the first clause.
        b, = {x>>1 & 1 for x in range(16) if active[x] == mode}
        h3 = np.kron(np.kron(H, H), np.kron(np.eye(2), H))
        gate = eye[np.arange(16) ^ target ^ (2*b)] @ h3
    else:
        v = state - eye[target]
        gate = eye - 2 * np.outer(v,v) / (v @ v)
    np.testing.assert_allclose(gate @ state, eye[target], atol=1e-13)
    return gate


def cell(word, l, controls, pair, shifted):
    rows = indexed(controls+(l,), pair)
    target = sum(word[i]<<j for j,i in enumerate(controls))
    active, phase = [], np.ones(32)
    for x in range(16):
        a, b = [int(x & (mask & 15) == (value & 15)) for mask,value in rows]
        mask, value = rows[0]
        second = ((x ^ 1) & (mask & 15)) == (value & 15)
        active.append((a or second) if shifted else (a or b))
        for bit in (0,1):
            z = x + 16*bit
            first = report(z, rows)
            if shifted:
                parity = (first ^ report(z ^ 1, rows)) & 1
            else:
                parity = first & 1 if a else int(b and not first & 2)
            phase[z] = (-1)**parity
    assert sum(active) == (8 if shifted else 7)
    h = np.kron(H, np.eye(16))
    c = np.zeros((32,32))
    for j in (0,1):
        c[16*j:16*j+16,16*j:16*j+16] = target_map(active,j,target,shifted)
    mixer = h @ c @ h
    flip = np.eye(32)[np.arange(32)^16]
    assert np.max(abs(mixer @ flip - flip @ mixer)) < 1e-13
    gate = mixer * phase
    assert np.max(abs(gate.T @ gate - np.eye(32))) < 1e-13
    psi = gate @ (np.ones(32) / sqrt(32))
    assert np.max(abs(gate.T @ psi - 1/sqrt(32))) < 1e-13
    assert abs(sum((h @ (phase/sqrt(32)))[16:]**2) - sum(active)/16) < 1e-13
    out = psi[[target,target+16]]
    assert abs(out @ out - 1) < 1e-13
    return out


def prepare(rows, shifted):
    word, blocks = recover(rows)
    psi = np.ones(1)
    for l,controls,pair in blocks:
        psi = np.kron(cell(word,l,controls,pair,shifted), psi)
    return word, [g[0] for g in blocks], psi


def clock(psi, valid, length):
    """Keep all clock bins, including when every bit pattern is rejected."""
    v = psi.copy()
    hits = []
    for j in range(length):
        hits.append(v[valid] @ v[valid])
        if j+1 != length:
            v[valid] *= -1
            v = 2*(psi @ v)*psi - v
        assert abs(v @ v - 1) < 2e-11
    p = sum(hits)/length
    assert abs(p-grover_probability(min(1.,hits[0]),length)) < 1e-10
    return p

def check(r, sign, p=None):
    rows = emit(r, sign)
    n = 5*r + 4
    verifier = indexed(tuple(range(1,n+1)), rows)
    assert unit_solution(rows, sign ^ 1) is None
    ans = unit_solution(rows, sign)
    direct = tuple(ans[i] for i in range(1,n+1))
    if p:
        answer, calls = forced(p, p.mask(rows), 0)
        assert calls[sign] == ("live", direct)
        assert answer == sign and calls[1-sign][0] == "empty"
        assert tuple(map(len,calls[1-sign][1])) == (r,r-1)
    assert direct[0] == sign
    for shifted in (False,True):
        word, ls, psi = prepare(rows, shifted)
        assert len(ls) == r and len(word)+len(ls) == n
        passed = np.zeros(len(psi), dtype=bool)
        pin = np.zeros(len(psi), dtype=int)
        for pattern in range(len(psi)):
            trial = word | {l: (pattern>>i)&1 for i,l in enumerate(ls)}
            bits = tuple(trial[i] for i in range(1,n+1))
            value = sum(bit << i for i,bit in enumerate(bits))
            passed[pattern] = not report(value,verifier)
            pin[pattern] = bits[0]
            assert passed[pattern] == (bits == direct)
        assert sum(passed) == 1
        mass = psi[passed] @ psi[passed]
        assert abs(mass-(1. if shifted else BASE**r)) < 1e-12
        live, dead = [clock(psi,passed & (pin==x),4) for x in (sign,sign^1)]
        assert dead == 0.0
        print(n,len(rows),sign,int(shifted),len(psi),
              '%.12f %.12f %.1f' % (mass,live,dead))


def main():
    print("sites clauses sign shifted outputs raw clock4 wrong")
    public = Public(24)
    for r in (4,6,10):
        for b in (0,1):
            check(r,b,public if r==4 else None)
    for r in (256,2048,16384):
        print("analytic",r,"raw %.9g clock4 %.9g" % (BASE**r,grover_probability(BASE**r,4)))


if __name__ == "__main__":
    main()
