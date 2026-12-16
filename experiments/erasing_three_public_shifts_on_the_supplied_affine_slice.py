"""Two parallel literal reports. The second has three possible addresses.

All 1024 Fourier labels are assigned by a public permutation. Walsh transforms
are unnormalized on signed integers. The active trial check uses both public
signs and the full verification of the original hash body.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import prod
from random import Random

import numpy as np

from charging_free_extensions_to_orient_public_signed_clauses import (
    affine_point, bit, pairs, rank, scramble, violated)
from naming_a_multiparty_dnf_term_in_public_clause_activations import public_rows, verify
from one_activation_body_for_all_hashes_and_parity_masks import HashBody, parity

EDGES = tuple(combinations(range(5), 2))
SHIFTS = (3, 12, 24, 24)
RELEVANT = tuple(e for e, (i, j) in enumerate(EDGES)
                 if any(not parity(t & (1 << i | 1 << j)) for t in SHIFTS))
OTHER = tuple(e for e in range(10) if e not in RELEVANT)


def insert(n, where):
    return sum(((n >> i) & 1) << k for i, k in enumerate(where))


def forbidden(a, d):
    return sum(1 << k for k, (i, j) in enumerate(EDGES)
               if (a >> i ^ a >> j) & 1 and not ((d >> i ^ d >> j) & 1))


def small_table():
    # Addresses i pack selector in the top two bits, anchors in the
    # middle five bits, then one more fair bit. Small bipartite matching.
    assert len(RELEVANT) == 8
    absent = [forbidden(i >> 1 & 31, SHIFTS[i >> 6]) for i in range(256)]
    options = [[j for j in range(256) if not insert(j, RELEVANT) & mask]
               for mask in absent]
    row = [-1]*256
    target = [None]*256
    def visit(i, seen):
        for j in options[i]:
            if j in seen:
                continue
            seen.add(j)
            if row[j] == -1 or visit(row[j], seen):
                row[j], target[i] = i, j
                return True
        return False
    for k in sorted(range(256), key=lambda i: len(options[i])):
        assert visit(k, set())
    assert sorted(target) == list(range(256))
    assert not any(insert(y, RELEVANT) & absent[i] for i, y in enumerate(target))
    return target


def selector_table():
    small = small_table()
    # Index = (selector * 32 + anchors) * 8 + three work bits.
    out = [insert(small[i//4], RELEVANT) | insert(i % 4, OTHER) for i in range(1024)]
    assert sorted(out) == list(range(1024))
    assert not any(y & forbidden(i >> 3 & 31, SHIFTS[i >> 8])
                   for i, y in enumerate(out))
    return out


def pressure():
    # Check the increasing tests for every pair of address partitions.
    categories = Counter()
    def blocks(d):
        return [frozenset(i for i in range(5) if d >> i & 1 == b) for b in (0, 1)]
    def connected(v, s):
        keep = set([min(v)])
        for j in range(len(v)):
            for i, e in enumerate(EDGES):
                if s >> i & 1 and v.issuperset(e) and keep.intersection(e):
                    keep.update(e)
        return v == keep
    # Cache the events as 1024-bit masks.
    reach = {frozenset(x): sum(int(connected(frozenset(x), s)) << s
                               for s in range(1024))
             for l in (2, 3) for x in combinations(range(5), l)}
    for d1, d2 in product(range(16), repeat=2):
        parts = [blocks(d) for d in (d1, d2)]
        tr = [[frozenset(c) for g in p for c in combinations(sorted(g), 3)]
              for p in parts]
        hit = next(((a,b) for a,b in product(*tr) if len(a & b) >= 2), None)
        if hit:
            tests = hit
            limit = 8
        else:
            tests = parts[0]+parts[1]
            assert all(sorted(map(len, p)) == [2, 3] for p in parts)
            limit = 4
        event = (1 << 1024)-1
        for z in tests:
            event &= reach[z]
        mark = event.bit_count()
        worst = max(sum((event >> (1023 ^ forbidden(a, d))) & 1
                        for a in range(32)) for d in (d1,d2))
        assert worst <= limit and mark >= (320 if hit else 144)
        categories[mark, worst] += 1
    assert sum(categories.values()) == 256
    print("two partitions, counts out of 1024 vs 32", sorted(categories.items()))


def source(pin=None):
    cs = []
    for group in combinations(range(1, 6), 3):
        for signs in product((1, -1), repeat=3):
            if len(set(signs)) == 2:
                cs.append(tuple(i*s for i,s in zip(group, signs)))
    for k, (i,j) in enumerate(EDGES, 6):
        c = i+1, j+1, -k
        cs.extend((c, tuple(-s for s in c)))
    if pin in (0, "no"):
        cs.append((-1, -2, -3))
    if pin in (1, "no"):
        cs.append((1, 2, 3))
    return scramble(15, cs, 254)


class Print:
    def __init__(self, pin):
        self.rows = cs = source(pin)
        a, private, core = pairs(15, cs)
        assert len(a) == 5 and len(private) == 10
        pair = {(i,j): k for k,(i,j,_,_) in private.items()}
        g = {a[0]: 0}
        for j in a[1:]:
            g[j] = private[pair[a[0], j]][2]
        leaves = [pair[a[i],a[j]] for i,j in EDGES]
        for k in leaves:
            i,j,c,l = private[k]
            assert c == g[i] ^ g[j]
            g[k] = g[i] ^ l
        self.wires = tuple(v-1 for v in a+leaves)
        self.flip = sum(g[i+1] << i for i in range(15))
        self.in_word = [self.raw(u) for u in range(1 << 15)]
        self.legal = [v for v in self.in_word if not any(violated(c,v) for c in cs)]
        assert len(self.legal) == (2 if pin is None else 0 if pin == "no" else 1)
        assert set(self.legal) <= {self.raw(0), self.raw(32767)}
        if pin is not None:
            return
        # Every nonconstant anchor group produces a different visible report.
        self.core = self.port(core)
        self.core_in = {y:x for x, y in enumerate(self.core[:32]) if y}
        assert len(self.core_in) == 30 and self.core[0] == self.core[31] == 0
        incident = [[c for c in cs if k in map(abs,c)] for k in leaves]
        self.ports = [self.port(c) for c in incident]
        # Ignore leaf values of the data except through the pair of printed flags.
        self.flags = np.array([[v >> i & 1 for v in range(1024)]
                               for i in range(10)], dtype=np.int8)

    def port(self, clauses):
        # One entry for every actual assignment, in normalized coordinates.
        return np.array([sum(int(violated(c,x)) << i for i,c in enumerate(clauses))
                         for x in self.in_word], dtype=np.int64)

    def raw(self, u):
        return insert(u, self.wires) ^ self.flip

    def normalize_row(self, w):
        return sum(((w >> (i+1)) & 1) << j for j, i in enumerate(self.wires)) * 2 + (
            (w & 1) ^ parity((w >> 1) & self.flip))

    def response(self, table):
        phases = np.ones((1024, 1024), dtype=np.int32)
        yword = 32*np.arange(1024)
        for d, shift in enumerate(SHIFTS):
            for a in range(32):
                c, c1 = self.core[a], self.core[a^shift]
                assert c or c1
                decoded = self.core_in[c] if c else self.core_in[c1] ^ shift
                assert a == decoded
                out = np.zeros((10,1024), dtype=np.int8)
                read = 0
                for k,(i,j) in enumerate(EDGES):
                    for f in (0, shift):
                        x = decoded ^ f
                        if (x >> i ^ x >> j) & 1:
                            continue
                        report = self.ports[k][yword+x]
                        out[k] = ((x >> i) & 1) ^ (report != 0)
                        assert np.array_equal(out[k], self.flags[k])
                        read |= 1 << k
                        break
                for j in range(8):
                    i = 256*d+8*decoded+j
                    s = table[i]
                    assert s & read == s
                    phases[i] -= 2*((self.flags[:,s] @ out) & 1)
        actual = np.array([[1-2*parity(s&y) for y in range(1024)] for s in table])
        assert np.array_equal(actual, phases)
        return phases


def walsh(arr):
    """Apply a real Walsh matrix along the last axis on integer numerators."""
    out = np.ascontiguousarray(arr, dtype=np.int32).copy()
    n = arr.shape[-1]
    assert n.bit_count() == 1
    k = 1
    while k < n:
        level = out.reshape(-1,2,k)
        u = level[:,0,:].copy()
        level[:,0,:] += level[:,1,:]
        level[:,1,:] = u-level[:,1,:]
        k *= 2
    return out


def analyze(table, phases, norm_rows):
    # Low five columns are the anchors. Only the joint frequency / assignment
    # support of the extra work S is stored. It is uniquely fixed by the
    # selector, anchor and work words before the mixer.
    m = len(norm_rows)
    assert m <= 10 and rank([x >> 6 for x in norm_rows]) == m
    b = np.zeros(32, dtype=np.int32)
    label = np.zeros(1024, dtype=np.int32)
    for j,r in enumerate(norm_rows):
        b |= np.array([parity(r & (2*a+1)) << j for a in range(32)])
        label |= np.array([parity((r >> 6) & y) << j for y in range(1024)])
    sliced = (b[:, None] == label[None,:])
    index = np.arange(1024)
    anchors = index >> 3 & 31
    prior = sliced[anchors].astype(np.int32)
    assert int(prior.sum()) == 1 << (20-m)
    wave = prior * phases
    freq = walsh(wave)
    # (a,d,j) uncomputed from s by controlled XOR. The extra s remains.
    inv = np.argsort(table)
    assert np.array_equal(np.array(table)[inv], index)
    after = freq[inv]
    Q = np.arange(1 << m)
    y = np.zeros(1 << m,dtype=np.int32)
    phases_a = np.ones((32,1 << m),dtype=np.int32)
    for j,r in enumerate(norm_rows):
        y ^= ((Q >> j)&1)*(r >> 6)
        phases_a *= 1-2*(((b[:,None] & Q[None,:]) >> j)&1)
    S = index[:,None] ^ y[None,:]
    charge = phases_a[anchors[inv[S]],Q[None,:]]
    shifted = after[S,index[:,None]]
    assert np.count_nonzero(after) == (1 << (10+m))
    assert np.all(shifted*charge == (1 << (10-m)))
    # Remove the affine scalar before the Hadamards on both registers.
    done = walsh(walsh(shifted*charge).T)
    assert done[0,0] == 1 << 20 and np.count_nonzero(done) == 1
    omit = walsh(walsh(shifted).T)
    print("width", m, "initial terms", prior.sum(),
          "omitting row phase", Fraction(int(omit[0,0])**2, 1 << 40),
          "total after omission", Fraction(int(omit[:,0].astype(np.int64) @
                                                 omit[:,0].astype(np.int64)), 1 << 40))
    # Include every work outcome at the final zero word, even after dephasing.
    selector = inv[S] >> 8
    for coarse, want in [((0,1,2,2),Fraction(3,8)), ((0,0,1,1),Fraction(1,2)),
                         ((0,1,2,3),Fraction(1,4))]:
        marginal = np.array(coarse)[selector]
        whole = 0
        for t in sorted(set(coarse)):
            out = walsh(walsh(shifted*charge*(marginal == t)).T)
            col = out[:,0].astype(np.int64)
            whole += int(col @ col)
        assert Fraction(whole,1 << 40) == want
    # Explicit adjoint with each factor of two handled by rescaling
    # after an unnormalized Hadamard. Use the entire returned state.
    rest = walsh(walsh(done).T)
    assert not np.any(rest % (1 << (10+m)))
    rest = (rest >> (10+m))*charge
    back = np.zeros_like(after)
    back[S,index[:,None]] = rest
    erase = walsh(back[table])*phases
    assert np.array_equal(erase, 1024*prior)
    return done[0,0]


def sample_rows(witness, m, rng):
    # Condition a replay on one actual word passing, independent leading
    # leaf columns. Separate from the all-history probability calculation.
    while True:
        rows = [rng.randrange(1 << 15) for _ in range(m)]
        if rank([a >> 5 for a in rows]) == m:
            return tuple(2*a+parity(witness&a) for a in rows)


def signed_check(frame, norm_rows, mask, z):
    # Translate the actual rows back out of normalized coordinates.
    m = len(norm_rows)
    rows = []
    for r in norm_rows:
        v = insert(r >> 1, frame.wires)
        rows.append(2*v + ((r&1) ^ parity(frame.flip&v)))
    assert [frame.normalize_row(w) for w in rows] == list(norm_rows)
    body = frame.body
    full = rows + [0]*(body.q-1-m)
    history = body.history(m, 4, full, mask, z)
    # Only two orientations can pass the anchor constraints on a single
    # block. Ordinary and dead pin tests both use the same affine solver.
    delta = frame.raw(32767) ^ frame.raw(0)
    choices = sorted(x for x in [frame.raw(0),frame.raw(32767)]
                     if not any(violated(c,x) for c in frame.rows))
    affine = [delta] if len(choices) == 2 else []
    cand = affine_point(choices[0], affine, rows) if choices else None
    genuine = [v for v in frame.legal if all(parity((r >> 1)&v) == r&1 for r in rows)]
    assert (cand in genuine) if genuine else (cand is None)
    w = frame.raw(0) if cand is None else cand
    correct = z ^ parity(mask & body.field.tag(w, body.t))
    # Check both signed public activations, keeping the failure amplitude.
    allowed = []
    for b, trial in enumerate(public_rows(body, None, history)):
        ok = verify(body, history, b, trial, body.complete(history, b, [w]))
        assert ok == (w in genuine and b == correct)
        allowed.append(ok)
    # The clean matrix entry of the fair failure coin with a sign and
    # adjoint is 0, that of an accepted word is its sign.
    value = int(allowed[0])-int(allowed[1])
    if not genuine:
        assert value == 0
        return "dead"
    signs = {z ^ parity(mask & body.field.tag(v, body.t)) for v in genuine}
    if len(signs) == 1:
        assert value == 1-2*next(iter(signs))
        return "positive" if value == 1 else "negative"
    return "mixed"


def exact_rate(body, k):
    # For k=2 the two orientations differ on anchors, so conditional
    # on ANY fixed leaf columns their affine survivors are independent.
    total = solved = 0
    for m in range(body.q):
        prob = Fraction(body.q-4 + 4*body.q*(m == 0), body.q**2)
        hit = Fraction(1,1 << m)
        mass = prob * (hit if k == 1 else 2*hit-Fraction(3,2)*hit*hit)
        full = prod(1-Fraction(1 << i,1024) for i in range(m)) if m <= 10 else 0
        total += mass
        solved += mass * full
    print("words", k, "all-width forced", total,
          "score given forced", solved/total, float(solved/total))
    assert solved/total > Fraction(99,100)


def main():
    pressure()
    table = selector_table()
    print("permutation", len(table), "fixed shifts", SHIFTS, "unused edges", OTHER)
    orig = Print(None)
    phases = orig.response(table)
    rng = Random(1412)
    tests = [sample_rows(32767*(j % 2), m, rng)
             for j,m in enumerate([0,1,3,6,9,10])]
    for rows in tests:
        analyze(table, phases, rows)
    for pin in (None,0,1,"no"):
        frame = orig if pin is None else Print(pin)
        frame.body = HashBody(15, frame.rows)
        if pin in (None,0):
            exact_rate(frame.body, len(frame.legal))
        results = Counter()
        for j, rows in enumerate(tests):
            for z in (0,1):
                mask = 2 if j == 0 else 0b10011001
                results[signed_check(frame, rows, mask, z)] += 1
        print("pin", pin, frame.body.n, len(frame.body.base), sorted(results.items()))
        if pin == "no":
            assert results["dead"] == 12
        else:
            assert results["positive"] == results["negative"] > 0
        if pin is None:
            assert results["mixed"] > 0
    print("complete signed trials", 2*len(tests)*2*4)


if __name__ == "__main__":
    main()
