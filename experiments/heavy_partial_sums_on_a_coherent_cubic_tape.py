"""Measured coherent controls, adjacent sum lists and entropy of a missed gap.

Rational raw amplitudes use Gaussian integers in the six-control comparison.
All SVD and entropy checks have tolerance. No conditional samples are assumed.
"""
from collections import Counter, defaultdict
from itertools import combinations, product
from math import log2, sqrt
from random import Random

import numpy as np
import sympy as sp

from fair_selector_mass_on_the_cubic_graph import cubic, linear, run
from one_affine_slice_per_guard_layer import entropy
from sidon_interfaces import rank


TOL = 2e-9


def by_value(array):
    out = defaultdict(list)
    for i,v in enumerate(array):
        out[v].append(i)
    return out


def signal(g,j,x):
    hi = x >> j << j
    return sum(((r & hi).bit_count() & 1) << a for a,(r,_) in enumerate(g[:j]))


def prefix(g,h,j,t):
    rows = [(r & ((1 << j)-1), c ^ (t >> i & 1)) for i,(r,c) in enumerate(g[:j])]
    return [linear(h,run(rows,z)[0]) for z in range(1 << j)]


def cut(g,h,c,graph,psi,words,j,cap,eps,counts):
    m = len(g)
    K = rank([r >> j for r,_ in g[:j]])
    M = psi.reshape(-1,1 << j).T
    U,S,V = np.linalg.svd(M,full_matrices=False)
    actual = int((S > 1e-10).sum())
    r = min(cap,actual)
    U = U[:,:r]
    T = (U*S[:r]) @ V[:r]
    tail = float((S[r:]**2).sum())
    assert abs(np.linalg.norm(T-M)**2-tail) < TOL
    assert abs(np.linalg.norm(T)**2+tail-1) < TOL
    mu = (np.abs(T)**2).sum(axis=0)
    leverage = (np.abs(U)**2).sum(axis=1)
    # The inherited product-measure comparator, used on the true rank truncation.
    assert np.max(np.abs(T)**2 - np.outer(leverage,mu)) < TOL
    rho,sigma = eps/2, eps*eps/(8*cap)
    left,right = {},{}
    low = np.zeros_like(M,dtype=bool)
    groups = by_value([signal(g,j,words[s << j]) for s in range(M.shape[1])])
    assert len(groups) <= 1 << K
    bare = prefix(g,h,j,0)
    for t,suffixes in groups.items():
        vals = prefix(g,h,j,t)
        le = by_value(vals)
        right_sums = [linear(h,words[s << j] >> j << j) for s in suffixes]
        ri = by_value(right_sums)
        for a,s in product(range(1 << j),suffixes):
            x = words[s << j | a]
            assert signal(g,j,x) == t
            assert linear(h,x) == vals[a] ^ linear(h,words[s << j] >> j << j)
            if vals[a] != bare[a] and abs(M[a,s]) > 1e-9:
                counts['bare mismatch'] += 1
        mass = mu[suffixes].sum()
        q = {v:mu[[suffixes[k] for k in ks]].sum()/mass if mass else 0.
             for v,ks in ri.items()}
        E = {u:U[row].conj().T @ U[row] for u,row in le.items()}
        diag = {u:float(np.trace(e).real) for u,e in E.items()}
        assert abs(sum(diag.values())-r) < TOL
        left[t] = {u for u in le if diag[u] > rho}
        right[t] = {v for v in ri if q[v] > sigma}
        assert len(left[t]) <= r/rho+TOL and len(right[t]) <= 1/sigma+TOL
        # Frobenius weights of off-diagonal blocks of UU*.  No phase deletion.
        W = {(u,w):max(0.,float(np.vdot(e,f).real))
             for u,e in E.items() for w,f in E.items() if u != w}
        assert sum(W.values()) <= r+TOL
        pair_charge = 0
        hit = 0
        for v,idx in ri.items():
            if v in right[t]:
                continue
            pos = [suffixes[k] for k in idx]
            D = [u for u in le if u not in left[t] and u ^ v ^ c in graph]
            rows = [a for u in D for a in le[u]]
            if not rows:
                continue
            low[np.ix_(rows,pos)] = True
            off = sum(W[u,w] for u in D for w in D if u != w)
            eigen = float(np.linalg.eigvalsh(U[rows].conj().T @ U[rows])[-1])
            assert eigen <= rho+sqrt(off)+TOL
            value = np.linalg.norm(T[np.ix_(rows,pos)])**2
            assert value <= eigen*mu[pos].sum()+TOL
            pair_charge += q[v]*off
            hit += value
            counts['nonempty light sums'] += 1
            counts['positive overlap'] += int(off > TOL and q[v] > TOL)
        assert pair_charge <= 2*r*sigma+TOL
        assert hit <= (rho+sqrt(2*r*sigma))*mass+TOL
    full,ret = np.linalg.norm(M[low])**2, np.linalg.norm(T[low])**2
    assert ret <= eps+TOL and full <= (sqrt(ret)+sqrt(tail))**2+TOL
    counts['missed positive cuts'] += int(full > TOL)
    return left,right,tail,full,actual,len(groups),K


def adjacent_lists(g,h,c,graph,left,right):
    ans = set()
    for j in range(1,len(g)+1):
        for t,B in right[j].items():
            for bit in (0,1):
                earlier = (t & ((1 << (j-1))-1)) ^ sum(
                    ((r >> (j-1) & bit) << k) for k,(r,_) in enumerate(g[:j-1]))
                A = left[j-1].get(earlier, set())
                shift = c ^ bit*h[j-1]
                pairs = [u ^ v ^ shift for u,v in product(A,B) if u ^ v ^ shift in graph]
                assert len(pairs) <= len(B)+sqrt(2*len(B))*len(A)+TOL
                ans.update(pairs)
    return ans


def audit(g,h,c,graph,psi,cap,eps,counts,keep=lambda z: True):
    m = len(g)
    words = [run(g,z)[0] for z in range(1 << m)]
    labels = [c ^ linear(h,x) for x in words]
    psi = np.asarray(psi,dtype=complex)
    psi /= np.linalg.norm(psi)
    weight = np.abs(psi)**2
    left,right = {0:{0:{0}}},{m:{0:{0}}}
    tails = miss = 0
    ranks,ns = [],[]
    k = 0
    for j in range(1,m):
        a,b,t,f,r,d,width = cut(g,h,c,graph,psi,words,j,cap,eps,counts)
        left[j],right[j] = a,b
        ranks.append(r)
        ns.append(d)
        tails += t
        miss += f
        k = max(k,width)
    cost = (sqrt((m-1)*eps)+sqrt(tails))**2
    assert miss <= cost+TOL
    adjacent = adjacent_lists(g,h,c,graph,left,right)
    assert len(adjacent) <= 32*m*(1 << k)*cap**1.5/eps**2
    groups = defaultdict(set)
    dist = Counter()
    total_gap = total_missing = 0.
    for z,x in enumerate(words):
        if labels[z] not in graph or not keep(z) or weight[z] == 0:
            continue
        w = weight[z]
        dist[labels[z]] += w
        us = [linear(h,x % (1 << j)) for j in range(m+1)]
        vs = [linear(h,x >> j << j) for j in range(m+1)]
        ts = [signal(g,j,x) for j in range(m+1)]
        A = [us[j] in left[j][ts[j]] for j in range(m)]
        B = [False]+[vs[j] in right[j][ts[j]] for j in range(1,m+1)]
        j = B.index(True)
        i = max(i for i in range(j) if A[i])
        bad = sum(not (A[v] or B[v]) for v in range(1,m))
        assert j-i <= 1+bad
        if j-i == 1:
            assert labels[z] in adjacent
        else:
            counts["positive gaps"] += 1
        total_gap += (j-i)*w
        total_missing += bad*w
        groups[i,j,ts[i],ts[j],us[i],vs[j]].add(labels[z])
    p = sum(dist.values())
    for (i,j,_,_,_,_),vals in groups.items():
        height = rank(h[i:j])
        assert 4*len(vals)**2 <= 9*(1 << height)
    assert total_missing <= miss+TOL and total_gap <= p+total_missing+TOL
    assert sum(w for y,w in dist.items() if y not in adjacent) <= miss+TOL
    if p > 0:
        fee = log2(m*(m+1)/2*24*(1 << (2*k))*cap**2/eps**3)
        assert entropy(dist) <= fee+total_gap/(2*p)+TOL
    return ranks,ns,k,p,len(adjacent),float(tails),float(miss)


def square():
    # The sum graph is not four-cycle-free. Two labels can exchange positions.
    graph = cubic(3)
    d = min(graph-{0})
    assert all(u ^ v in graph for u,v in product([0,d],repeat=2))
    for b in range(2,7):
        points = cubic(b)
        count = Counter(x ^ y for x in points for y in points if x != y)
        assert set(count.values()) == {2}
    print("swapped square and common-neighbor bound checked")


def six():
    g = [(34,1),(12,0),(32,0),(48,1),(32,1),(0,1)]
    h = [5,1,4,7,1,6]
    rows = np.array([[1, 1j*((z & 7).bit_count()%2),
                      (-1)**z*1j**z.bit_count(), (-1)**(z >> 5)] for z in range(64)])
    psi = rows.sum(axis=1)
    totals = np.array([linear(h,run(g,z)[0]) in cubic(2) for z in range(64)])
    incoherent = np.abs(rows)**2
    print("coherent vs constituent sums",int(sum(np.abs(psi[totals])**2)),
          int(sum(np.abs(psi)**2)),int(incoherent[totals].sum()),int(incoherent.sum()))
    exact = [sp.Matrix([[sp.Integer(int(x.real))+sp.I*int(x.imag) for x in row]
                        for row in psi.reshape(-1,1 << j).T]).rank() for j in range(1,6)]
    counts = Counter()
    for cap in (1,2,3):
        rk,ns,k,p,n,t,f = audit(g,h,0,cubic(2),psi.copy(),cap,.75,counts)
        assert (rk,ns) == (exact,[2,4,3,3,2]) and exact == [2,3,3,3,2]
        assert abs(p-105/200) < TOL
        print("six-control, cap, crossing, list, tail, missing",cap,k,n,t,f)
    print("six-control counts",counts)
    assert counts["bare mismatch"]


def varied():
    rng = Random(52875)
    counts = Counter()
    results = []
    for i in range(40):
        m = 10
        # Some free rows, some signed crossing rows with unbounded later fan-in.
        g = [(0,1) if i%4 == 0 or rng.random() < .7 else
             (rng.randrange(1 << (m-j-1)) << (j+1),rng.randrange(2)) for j in range(m)]
        h = [rng.randrange(64) for _ in g]
        psi = np.array([1+1j**(z.bit_count()+1)*(-1)**(z & 1) for z in range(1 << m)])
        cap = 1+i%3
        res = audit(g,h,i%8,cubic(3),psi,cap,.93,counts,lambda z: (z+i)%7 != 3)
        results.append(res[3:])
    assert all(counts[k] for k in ["positive gaps","positive overlap","missed positive cuts"])
    print("40 ten-control laws",counts)
    print("smallest and largest list",min(z[1] for z in results),max(z[1] for z in results))


if __name__ == "__main__":
    square()
    six()
    varied()
