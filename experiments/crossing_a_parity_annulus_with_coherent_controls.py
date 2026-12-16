"""Independent pulses on the projector pair and an added fixed data phase.

Python 3, NumPy, and the imports of the recovered check reader. Explicit
finite dilations with every atom and work flag kept. The long character
average and the polar operation are evaluated as matrices, without a
gate-level simulation of phase estimation.
"""
from math import comb, sqrt
from random import Random

import numpy as np

from checking_separate_penalties_on_one_hidden_parity_component import (
    diag, old_rows, support, system)
from recovering_the_public_checks_inside_a_scrambled_switch_graph import (
    Reader, parity, public_graph, tables)


def fixture():
    orig = Random(4477)
    triples, color = system(6, 9, orig)
    shift = 181 & ~7
    clauses = [(1, 2, 3)] + [tuple(-v if shift >> (abs(v)-1) & 1 else v for v in t)
                             for t in old_rows(triples, 3)]
    graph, rec = public_graph(tables(8, clauses, (2, 4)), orig)
    r = Reader(graph)
    x, = [j for j in range(256) if r.accepts(j)]
    # Convert back to the left/bridge/right order to audit the construction.
    coords = [(rec[a][1] >> 1, rec[a][2] >> 1) for a, _ in r.unary]
    def unroll(m, z):
        k = sum(p for i, (p, _) in enumerate(coords) if m >> i & 1)
        b = sum(p for i, (p, t) in enumerate(coords) if m >> i & 1 and
                bool(z >> i & 1) != bool(t))
        return k, b
    target = unroll(255, x)[1]
    assert target == (color << 2) ^ shift
    tests = [unroll(m, z) for m, z in r.clauses]
    tests.extend(unroll(m, (a ^ 1)*m) for m, a in r.equations)
    assert len(tests) == 39 and all(target & m != z for m, z in tests)
    return tests, [t << 2 for t in triples], target


class Detector:
    """J is uniform on all checks with flag zero. Q acts within each
    check, exterior word and flag. No eigenspace is discarded.
    """
    def __init__(self, tests, d):
        self.c = len(tests)
        self.N = len(d)
        self.x = np.zeros((self.N, self.N))
        self.layers = []
        lam = 1.
        for m, z in tests:
            inside = np.array([i for i in range(self.N) if i & ~m == 0])
            outside = np.array([i for i in range(self.N) if i & m == 0])
            g = inside[None, :] + outside[:, None]
            v = np.array([1-2*parity(i & z) for i in inside])[None, :]/d[g]
            w = np.linalg.norm(v, axis=1)
            rate = (d[g]**2).sum(axis=1)*(w/len(inside))**2
            lam = max(lam, float(rate.max()))
            v /= w[:, None]
            self.layers.append((g, v, rate))
        self.R = self.c * (lam+1)
        for g, v, rate in self.layers:
            rate /= lam+1
            self.x[g[:, :, None], g[:, None, :]] += (
                rate[:, None, None]*v[:, :, None]*v[:, None, :]/self.c)

    def j(self, b):
        w = np.zeros((self.c, 2, *b.shape), dtype=complex)
        w[:, 0] = b / sqrt(self.c)
        return w

    def jt(self, w):
        return w[:, 0].sum(axis=0) / sqrt(self.c)

    def q(self, w):
        ans = np.zeros_like(w)
        ans[:, 1] = w[:, 1]
        for out, b, (g, v, rate) in zip(ans, w, self.layers, strict=True):
            a = np.einsum("ij,bijr->bir", v, b[:, g])
            z = np.sqrt(rate*(1-rate))[:, None]
            out[0, g] = v[:, :, None]*(rate[:, None]*a[0]+z*a[1])[:, None, :]
            out[1, g] += v[:, :, None]*(z*a[0]-rate[:, None]*a[1])[:, None, :]
        return ans


def control(rng):
    a = rng.normal(size=(2, 2))+1j*rng.normal(size=(2, 2))
    return np.linalg.qr(a)[0]


def histories(dil, target, triples):
    # Noncommuting controls on an entangled work qubit. Unconditioned probabilities.
    rng = np.random.default_rng(5251)
    f = np.zeros((dil.N, 2), complex)
    f[0, 0] = 1
    g = f*0
    state = dil.j(f)
    raw = dil.q(state)
    assert np.linalg.norm(dil.q(raw)-raw) < 1.e-12
    assert np.linalg.norm(dil.jt(raw)-dil.x@f) < 1.e-12
    reach = {0, *(j >> 3 for j in triples)}
    illegal = [i for i in range(dil.N) if i >> 3 not in reach]
    assert np.linalg.norm(dil.jt(raw)[illegal]) < 1.e-12
    spill = np.linalg.norm(raw[:, :, illegal])
    assert spill > .001
    print("raw exit absent from clean Gram", round(float(spill), 9))
    ket = np.array([1-2*parity(i & target) for i in range(dil.N)])/sqrt(dil.N)
    for j in range(1, 102):
        u, v = control(rng), control(rng)
        if j % 2:
            proj = dil.q(state)
            f, g = f@u, g@v+f@(v-u)
        else:
            proj = dil.j(dil.jt(state))
            f = f@v + dil.x@g@(v-u)
            g = g@u
        state = state@u + proj@(v-u)
        if j in (1, 13, 48, 101):
            error = np.linalg.norm(state-dil.j(f)-dil.q(dil.j(g)))
            assert error < 1.e-12 and abs(np.linalg.norm(state)-1) < 1.e-12
            all_out = np.linalg.norm(np.einsum("j,abjc->abc", ket, state))**2
            clean = np.linalg.norm(ket@dil.jt(state))**2
            print("steps, true all, clean, vector error", j,
                  round(float(all_out), 10), round(float(clean), 10), "%.2g" % error)
            assert all_out > clean+1.e-6


def address(dil, triples, target):
    # Base three is enough here, even for unrestricted digit support.
    # The general polynomial-period argument uses bounded support instead.
    n = dil.N.bit_length()-1
    score = np.array([sum(3**i for i in range(n) if s >> i & 1) for s in range(dil.N)])
    period = 1 << (2*int(max(score))).bit_length()
    omega = (score[:, None]-score[None, :]) % period
    identity = np.eye(dil.N)
    raw = 2*dil.x-identity
    labels = {0}
    index = np.arange(dil.N)
    phi = np.exp(2j*np.pi*score/period)
    # The two nonbridge left bits are directly pinned to zero.
    # Prepare their flat Walsh superposition before using the fixed detector.
    vec = identity[:, :4].sum(axis=1)/2
    for m in triples:
        # Eight frequencies. Compute the exact character average by congruence.
        wanted = {(score[s]-score[s ^ m]) % period for s in range(dil.N)}
        assert len(wanted) == 8
        op = -np.isin(omega, list(wanted)).astype(float)*raw/len(wanted)
        assert np.count_nonzero(op) == dil.N
        assert np.min(abs(op[index, index ^ m])) >= 1/(32*dil.R)-1.e-13
        polar = np.sign(op)
        sign = 1-2*parity(target & m)
        assert np.array_equal(polar, sign*identity[:, index ^ m])
        # Clock sectors reveal the present bits of this move, via the echo.
        echo = phi*phi[index ^ m].conj()
        assert np.allclose(phi[:, None]*polar@np.diag(phi.conj())@polar, np.diag(echo))
        for a in range(dil.N):
            assert np.array_equal(omega[index, index ^ m] == omega[a, a ^ m],
                                  (index & m) == (a & m))
        if m not in labels:
            labels.update({s ^ m for s in labels})
            vec = (vec + polar@vec)/sqrt(2)
            assert abs(np.linalg.norm(vec)-1) < 1.e-13
    assert len(labels) == 32
    # The coefficients of independent rows have a unique inverse on the support.
    # Check the final probabilities after erasing them.
    colors = [sum((1-2*parity(i & j))*v for j, v in enumerate(vec))/sqrt(dil.N)
              for i in range(dil.N)]
    law = np.array(colors).reshape(-1, 4)**2
    assert np.count_nonzero(law.sum(axis=1) > 1.e-14) == 2
    p = law[target >> 2].sum()
    assert abs(p-.5) < 1.e-12
    assert abs(law[target >> 2, target & 3]-.5) < 1.e-12
    print("period, shifts, full word", period, len(triples), round(float(p), 9))


def controls():
    tests, triples, t = fixture()
    for pair in ([1/sqrt(2)]*2, [.6, .8]):
        d = np.kron(diag(5), np.kron(pair, diag(2)))
        dil = Detector(tests, d)
        histories(dil, t, triples)
        address(dil, triples, t)


def colored_rows(n, rng):
    """Finite large-shape test. Balanced degrees and color compatibility.
    Check leaf support only on tested neighborhoods, not global girth.
    """
    equal = list(range(n//2))
    rest = list(range(n//2, n))
    seen = set()
    for _ in range(8):
        rng.shuffle(equal)
        rng.shuffle(rest)
        for i in range(n//4):
            seen.add(tuple(sorted((*equal[2*i:2*i+2], rest[i]))))
        for i in range(n//4, n//2, 3):
            seen.add(tuple(sorted(rest[i:i+3])))
    return sorted(seen)


def annulus():
    rng = Random(94422)
    for n in (384, 1536, 6144):
        rows = colored_rows(n, rng)
        by_pos = [[] for _ in range(n)]
        for i, row in enumerate(rows):
            for v in row:
                by_pos[v].append(i)
        assert max(map(len, by_pos)) <= 8
        assert len(basis_of_rows(rows)) == n-1
        # Construct three successive joined triples around the bridge.
        tested = 0
        ratios = []
        for i in by_pos[0]:
            linked = next(j for j in by_pos[rows[i][1]] if
                          len(set(rows[j]) & set(rows[i])) == 1)
            a = set(rows[i]) | set(rows[linked])
            fresh = next(v for v in rows[linked] if v not in rows[i])
            last = next(j for j in by_pos[fresh] if len(set(rows[j]) & a) == 1)
            for path in [[i], [i, linked], [i, linked, last]]:
                y = set()
                for e in path:
                    y.symmetric_difference_update(rows[e])
                y.discard(0)
                assert any(len(y.intersection(rows[e])) >= 2 for e in path)
                # Relative rate at each of the two bridge labels. The left
                # factor outside the bridge cancels in the diagonal term.
                w = len(y)
                b = n-1
                inv = [comb(b, w)/comb(b, w+j) if w+j >= 0 else 0.
                       for j in range(-3, 4)]
                for bridge in (.6, .8):
                    up = 0.
                    total = 0.
                    for p in rows:
                        count = len(y.intersection(p))
                        size = 3-int(0 in p)
                        a = sum(comb(count, i)*comb(size-count, j)*inv[3+j-i]
                                for i in range(count+1) for j in range(size-count+1))/16
                        if size != 3:
                            a /= bridge**2
                        total += a
                        if 2*count <= size:
                            up += a
                    assert total >= (b-w)**2/(16*w*w)
                    ratios.append(up/total)
                    tested += 1
        print("registers, rows, cases and worst up/total",
              n, len(rows), tested, round(max(ratios), 9))


def basis_of_rows(rows):
    # Pivot on the least occupied column. Store triangular rows as bitsets.
    pivots = {}
    for row in rows:
        v = sum(1 << i for i in row)
        while v:
            p = v.bit_length()-1
            if p not in pivots:
                pivots[p] = v
                break
            v ^= pivots[p]
    return pivots


if __name__ == "__main__":
    controls()
    annulus()
