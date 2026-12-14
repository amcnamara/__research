"""Coherent crossing, a joint record, and dephasing at the cubic readout."""

from collections import Counter, defaultdict
from math import log2, sqrt
from random import Random

import numpy as np

from cubic_cut_release_and_schmidt_tail_equality import example, discarded
from fair_selector_mass_on_the_cubic_graph import cubic, linear, run
from heavy_partial_sums_on_a_coherent_cubic_tape import prefix, signal
from one_affine_slice_per_guard_layer import entropy

TOL = 2e-10


def joint(b):
    # Left 2b, zero center, right 2b. Center private workspace retains both coins.
    n, w = 1 << b, 2*b
    graph = sorted(cubic(b))
    eps = 0.5
    probs = [Counter() for _ in range(4)]
    next_totals = set()
    for a in range(n*n):
        seen = [set() for _ in range(w)]
        for y in graph:
            d = a ^ y
            tape = (d << (w+1)) | a
            assert (tape & (n*n-1)) ^ (tape >> (w+1)) == y
            # Conditional on the left transmission, the full prefix row is fixed.
            for j in range(1, w+1):
                seen[j-1].add((a >> j << j) ^ d)
            # At cut w+1 the right copy d is deterministic and on the list.
            next_totals.add((d, tape >> (w+1)))
            for cnt, key in zip(probs, (a,d,(a,d),()), strict=True):
                cnt[key,y] += 1
        assert all(len(s) == n and 1/n <= eps**2/8 for s in seen)
    assert sorted(next_totals) == [(d,d) for d in range(n*n)]
    info = []
    for cnt in probs:
        marginal = Counter()
        for (key,_),weight in cnt.items():
            marginal[key] += weight
        info.append(b + entropy(marginal)-entropy(cnt))
    assert np.allclose(info, [0,0,b,0], rtol=0, atol=TOL)
    # Actual first-cut map: a retained local copy and a transmitted register.
    # The coefficients use the orthogonal graph-word basis on the right.
    coeff = np.eye(n)/sqrt(n)
    assert np.linalg.matrix_rank(coeff) == n
    assert np.min((coeff**2).sum(axis=0)) > eps**2/(8*n)
    print("joint, b, positions, tapes, information I/J/both/neither, send rank",
          b, (w,w+1), n**3, np.round(info,7).tolist(), n)


def hadamard(x):
    y = x.copy()
    d = x.shape[-1]
    for k in range(d.bit_length()-1):
        t = y.reshape(-1,2,1 << k)
        a,b = t[:,0].copy(), t[:,1].copy()
        t[:,0],t[:,1] = a+b,a-b
    return y / sqrt(d)


def sharp(b, alpha, cap):
    p = 1/b**2
    deltas = [discarded(b,p,alpha,j,cap) for j in range(1,2*b)]
    h = entropy(Counter({0:1-alpha,1:alpha})) if alpha < 1 else 0.
    h += alpha * log2((1 << b)-1)
    # Mix in a real b-qubit send with probability p/b. In that branch
    # swap the input to unused local workspace. Add an independent zero site
    # on the left for the sender. The input tail there is zero.
    r = p/b
    kept = (1-r)*p + r
    mean_send = b*r/kept
    dephased_keep = (1-r)*2**(-b) + r
    assert mean_send < 1 and sum(deltas) <= 2*b*p*alpha + TOL
    if b <= 7:
        word = example(b,p,alpha)
        tape = hadamard(word)
        amp = hadamard(tape)
        assert np.linalg.norm(amp-word) < TOL
        for j,delta in enumerate(deltas,1):
            s = np.linalg.svd(tape.reshape(-1,1 << j), compute_uv=False)
            assert abs(sum(s[cap:]**2)-delta) < TOL
        graph = sorted(cubic(b))
        coherent = amp[graph]**2
        assert abs(sum(coherent)-p) < TOL
        assert abs(entropy(Counter({i:v for i,v in enumerate(coherent) if v>0}))-h) < TOL
        # Uniform Walsh squared entries from every measured word, even after work copies.
        dephased = sum(tape**2)/len(tape)
        assert abs(len(graph)*dephased - 2**(-b)) < TOL
        mixed = (1-r)*coherent+r/len(graph)
        assert abs(sum(mixed)-kept) < TOL
    if b in (7,511):
        print("sharp b,alpha,R, coherent H/b, mixed tail/(bp), send, dephased send",
              b, alpha, cap, *(round(v,8) for v in
              (h/b, sum(deltas)/(b*kept), mean_send,b*r/dephased_keep)))


# A non-projective measurement broadcast from site zero, followed on its second
# result by two disjoint quantum wires. Each wire copies one computational bit
# to private receiver work and flips the receiving control before the Walsh layer.
M, EPS, EDGES = 10, .55, (2,6)
W = 1 << M
WORK = 1 << len(EDGES)


def instrument(psi):
    z = np.arange(W)
    norm = np.where(z & 1, .16, .81)
    work = sum(((z >> e) & 1) << k for k,e in enumerate(EDGES))
    sent = z ^ sum(((z >> e) & 1) << (e+1) for e in EDGES)
    out = np.zeros((2,WORK,W), dtype=complex)
    out[0,0] = psi * np.sqrt(norm)
    out[1,work,sent] = psi * np.sqrt(1-norm)
    return hadamard(out)


def crossing(j):
    return sum(e+1 == j for e in EDGES)


def matrix(amt,j):
    # Output rows indexed by prefix controls and all private receiver work there.
    d = 1 << sum(e+1 < j for e in EDGES)
    return amt.reshape(WORK//d,d,W >> j,1 << j).transpose(1,3,0,2).reshape(d << j,-1)


def trial(rng,seed):
    g = [(rng.randrange(W) >> (i+1) << (i+1), rng.randrange(2)) for i in range(M)]
    h = [rng.randrange(W) for _ in range(M)]
    offset = 0
    graph = cubic(5)
    flags = [run(g,z)[0] for z in range(W)]
    labels = [linear(h,x)^offset for x in flags]
    valid = np.array([v in graph for v in labels])
    # A coherent, generally entangled input. Test before and after a local herald.
    psi = hadamard(example(5,.6,.74)) * np.exp(1j*np.arange(W)*(seed+1))
    out = instrument(psi)
    prob = (abs(out)**2).sum(axis=1)
    assert abs(prob.sum()-1) < TOL
    missed,delta = 0.,0.
    a,b = {},{}
    widths = Counter()
    for j in range(1,M):
        u,s,v = np.linalg.svd(psi.reshape(-1,1 << j),full_matrices=False)
        trunc = instrument(np.outer(u[:,0]*s[0],v[0]).ravel())
        tail = sum(s[1:]**2)
        assert abs(np.linalg.norm(out-trunc)**2-tail) < TOL
        assert abs(np.linalg.norm(trunc)**2+tail-1) < TOL
        delta += tail
        bad = np.zeros((2,W),dtype=bool)
        for c in (0,1):
            rank = 1 << (c*crossing(j))
            block = matrix(trunc[c],j)
            left,d,_ = np.linalg.svd(block,full_matrices=False)
            r = int((d>1e-10).sum())
            assert r <= rank
            widths[r,c] += 1
            lev = (abs(left[:,:r])**2).sum(axis=1).reshape(-1,1 << j).sum(axis=0)
            mu = (abs(trunc[c])**2).sum(axis=0).reshape(-1,1 << j).sum(axis=1)
            read = {}
            dist = defaultdict(Counter)
            for z,weight in enumerate(mu):
                x = flags[z << j] >> j << j
                t = signal(g,j,x)
                dist[t][linear(h,x)] += weight
            for t,cnt in dist.items():
                totals = prefix(g,h,j,t)
                read[t] = totals
                load = Counter()
                for key,weight in zip(totals,lev,strict=True):
                    load[key] += weight
                a[c,j,t] = {k for k in load if load[k]>EPS/2}
                b[c,j,t] = {k for k in cnt if cnt[k]>EPS**2*sum(cnt.values())/(8*rank)}
                assert len(a[c,j,t]) <= 2*rank/EPS and len(b[c,j,t]) <= 8*rank/EPS**2
            for z in np.flatnonzero(valid):
                x = flags[z]
                t = signal(g,j,x)
                l = read[t][z % (1 << j)]
                y = labels[z] ^ l ^ offset
                assert y == linear(h,x >> j << j)
                bad[c,z] = l not in a[c,j,t] and y not in b[c,j,t]
        base = (abs(trunc)**2).sum(axis=1)[bad].sum()
        actual = prob[bad].sum()
        assert base <= EPS*(1-tail)+TOL
        assert actual <= (sqrt(base)+sqrt(tail))**2 + TOL
        missed += actual
    assert missed <= (sqrt((M-1)*EPS)+sqrt(delta))**2+TOL
    sw = sum(prob[:,valid].ravel())
    events = Counter()
    grouped = defaultdict(dict)
    num = 0
    for c in (0,1):
        for z in np.flatnonzero(valid & (prob[c]>0)):
            x = flags[z]
            j = next((k for k in range(1,M)
                      if linear(h,x >> k << k) in b[c,k,signal(g,k,x)]), M)
            i = next((k for k in range(j-1,0,-1)
                      if linear(h,x % (1 << k)) in a[c,k,signal(g,k,x)]),0)
            num += int(j-i > 1)
            v = linear(h,x >> j << j)
            t = signal(g,j,x)
            events[i,j,c,t,labels[z]] += prob[c,z]
            grouped[i,j,c,t,v][labels[z]] = (signal(g,i,x), linear(h,x % (1 << i)))
    assert sw > 0
    for (i,j,c,t,v),chosen in grouped.items():
        # For every actual label retain one witness earlier syndrome only.
        rowloads = Counter()
        for early,target in chosen.values():
            for row,total in enumerate(prefix(g,h,i,early)):
                if total == target:
                    rowloads[row] += 1
        assert max(rowloads.values()) <= 1.5*2**((j-i)/2)
        assert len(chosen) <= 3*(1 << (c*crossing(i)))*2**((j-i)/2)/EPS
    def charge(i,j,c):
        return c*(crossing(i)+crossing(j))

    def projected(*coords):
        out = Counter()
        for key,weight in events.items():
            out[tuple(key[d] for d in coords)] += weight
        return entropy(out)

    keys = projected(0,1)
    info = projected(0,1,4)+projected(0,1,2,3)-keys-entropy(events)
    assert info > -TOL
    weighted = sum(p*charge(i,j,c) for (i,j,c,t,y),p in events.items())
    assert abs(sum(events.values())-sw) < TOL
    assert projected(4) <= keys + info + weighted/sw + log2(24/EPS**3) + .5 + missed/(2*sw)+TOL
    gap = sum(p*(j-i-1) for (i,j,c,t,y),p in events.items())
    assert gap <= missed+TOL
    return sum(widths[2,c] for c in (0,1)),num,len(grouped),missed,sw,weighted,info


if __name__ == "__main__":
    for b in (5,6):
        joint(b)
    for b in (3,5,7,31,127,511):
        for alpha in (1,.375):
            for r in (1,b):
                sharp(b,alpha,r)
    rng = Random(7365)
    trials = [trial(rng,k) for k in range(24)]
    totals = np.sum(trials, axis=0)
    assert totals[0] == 48 and min(totals[1:]) > 0
    print("24 tests, rank two, nonadjacent, groups, misses, mass, weighted sends, info",
          np.round(totals,8).tolist())
