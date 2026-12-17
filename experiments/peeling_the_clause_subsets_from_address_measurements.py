"""BIAS. Real and substituted addresses in the masked clause experiment.

The solver gets the proposal and public generator data. It never gets the
old word, except inside a separately marked oracle comparison. The small
protected layout uses the reduced parameters of reading_a_free_suffix...
Its two final words are checked only on the generating side.
"""
from fractions import Fraction
from itertools import combinations
from random import Random
from unittest.mock import patch
import sys

import reading_a_free_suffix_after_the_hidden_odd_powers as tap


def bit(z):
    return z.bit_count() & 1


def signs(x):
    return 1 - 2*bit(x)


def table(rows):
    out = [0]
    for r in rows:
        out.extend([r ^ a for a in out])
    return out


def column(xs, i):
    return sum(((x >> i) & 1) << j for j,x in enumerate(xs))


def project(Q, x):
    return sum(bit(r & x) << i for i,r in enumerate(Q))


def peel(H, n, t, radius):
    # Inputs contain neither Q nor the U vectors, their basis or the signs.
    span = [0]
    coords = []
    for h in H:
        near = [i for i,y in enumerate(span) if (h^y).bit_count() <= 3*(t+1)]
        if not near:
            assert len(span) < 1 << t
            coords.append(len(span))
            span.extend([h^z for z in span])
        else:
            i, = near
            coords.append(i)
    rank = len(span).bit_length()-1
    code = table([column(coords, j) for j in range(rank)])
    lost = 0
    for y in code:
        if y.bit_count() <= 2*radius:
            lost |= y
    assert lost.bit_count() <= 2*radius*rank
    D = [0]*len(H)
    for j in range(n):
        a = column(H, j)
        correction = min((a^z for z in code), key=int.bit_count)
        assert correction.bit_count() <= radius
        correction &= ~lost
        while correction:
            pivot = correction & -correction
            D[pivot.bit_length()-1] |= 1 << j
            correction ^= pivot
    return lost,D,rank


def block_formula(n, word):
    F = []
    for i in range(0,n,4):
        x = word >> i
        for a in range(8):
            if a != x & 7:
                F.append((7 << i, a << i))
        F.append((11 << i, ((x^8)&11) << i))
        assert [y for y in range(16) if all((y<<i)&d != b for d,b in F[-8:])] == [x&15]
    return F


def masked(F, n, Q, L, seed, rare):
    rng = Random(seed)
    t = len(Q)
    comb = table(Q)
    assert min(a.bit_count() for a in comb[1:]) > 6*(t+1)
    # One occurrence per nonempty subset of each old scope, repeated L times.
    samples = []
    for a,f in F:
        d = a
        while d:
            for _ in range(L):
                u = rng.randrange(1,1 << (t-rare))
                for j in range(rare):
                    u |= (d == 8 << (4*j)) << (t-1-j)
                samples.append((d ^ comb[u],u,d,1^bit(d&f)))
            d = (d-1)&a
    rng.shuffle(samples)
    return list(zip(*samples))


def check(n=112, t=5, L=8, seed=455):
    rng = Random(seed)
    old = rng.getrandbits(n)
    F = block_formula(n,old)
    parts = [[rng.getrandbits(n+1) for _ in range(5)] for j in range(t)]
    aff = [table(row)[-1] for row in parts]
    Q = [v >> 1 for v in aff]
    offset = project(aff,1)
    z0 = offset ^ project(Q,old)
    comb = {a:i for i,a in enumerate(table(Q))}
    assert len(comb) == 1 << t
    for rare in (0,2):
        H,U,D,G = masked(F,n,Q,L,814,rare)
        p = len(H)
        lost,dec,r = peel(H,n,t,32*L)
        assert all(dec[i] == d for i,d in enumerate(D) if not (lost>>i & 1))
        # Analyse genuine and public substitute on exactly the same scopes.
        indices = [i for i,d in enumerate(dec) if d]
        observed = [comb[H[i]^dec[i]] for i in indices]
        assert observed == [U[i] for i in indices]
        votes = [[] for _ in range(n)]
        for i in indices:
            if dec[i].bit_count() == 1:
                votes[dec[i].bit_length()-1].append(i)
        hidden = [1 << j for j,v in enumerate(votes) if len(v)*2 < L]
        assert len(hidden) == rare
        tip = [i for j,v in enumerate(votes) if j%4 == 3 for i in v]
        assert len(tip) == (n//4-rare)*L
        # Only this extra positive control uses the secret to manufacture signs.
        oracle = [bit(d&old)^(rng.randrange(32)==0) for d in D]
        def experiment(labels):
            gap = []
            tips, agrees, masks = set(), [], []
            for z in range(1 << t):
                y = [g ^ bit(u & (z^offset)) for g,u in zip(labels,U)]
                # Analysis on the generating side, unavailable to scorer.
                agrees.append(sum(signs(b^(h&old)) for b,h in zip(y,H)))
                # Public response takes only H, y, Q, z, offset and old clauses.
                cleaned = [0]*p
                for i,u in zip(indices, observed):
                    cleaned[i] = y[i]^bit(u & (z^offset))
                tips.add(tuple(cleaned[i] for i in tip))
                candidate = sum(1<<j for j,v in enumerate(votes)
                                if len(v)*2>=L and sum(cleaned[i] for i in v)*2>len(v))
                masks.append(candidate)
                gap.append(any(project(Q,x)==z^offset and all(x&a != b for a,b in F)
                               for h in table(hidden) for x in [candidate^h]))
            assert len(tips)==len(set(masks))==1
            assert sum(agrees)==0
            return Fraction(agrees[z0],p), gap[z0]-Fraction(sum(gap),len(gap)), tips.pop()
        score, advantage, tipbits = experiment(G)
        _, ideal, _ = experiment(oracle)
        assert score==Fraction(1,7) and advantage==0 and ideal==1-Fraction(1,2**t)
        assert all(len(set(tipbits[i:i+L]))==1 for i in range(0,len(tipbits),L))
        print("rows, rank, lost rows, missing bits",p,r,lost.bit_count(),len(hidden))
        print("true residual, verified advantage, supplied upper control",score,advantage,ideal)
    return F,n,old,parts,z0



def signed_pair(F,n,old,parts,z0):
    # Reuse the signed late compiler and the small private guard unchanged.
    pad = 4096
    def source():
        g = 9
        first = g+tap.B
        clauses = list(tap.group(g))
        word = old << (first-1)
        word |= tap.X[z0&7] | ((z0>>3)<<6)
        count = first+n+4
        for d,f in F:
            clauses.append(tuple((first+i)*(-1 if ((f>>i)&1) else 1)
                                 for i in range(n) if ((d>>i)&1)))
        def fresh(v):
            nonlocal count,word
            count += 1
            word |= v << (count-1)
            return count
        def add(a,b):
            out = fresh(tap.bit(word,a)^tap.bit(word,b))
            clauses.extend([(a,b,-out),(a,-b,out),(-a,b,out),(-a,-b,-out)])
            return out
        def copy(a,b):
            clauses.extend(tap.ternary((-a,b),pad))
            clauses.extend(tap.ternary((a,-b),pad))
        def total(names):
            a = names[0]
            for b in names[1:]:
                a = add(a,b)
            return a
        for j,(target,rows) in enumerate(zip(tap.TAPS,parts,strict=True)):
            marker = first+n+j
            clauses.extend(tap.ternary((-marker,g),pad))
            terms = [marker]
            for row in rows:
                i = fresh(row&1)
                clauses.extend(tap.ternary((i if row&1 else -i,),pad))
                for h in range(n):
                    if row>>(h+1)&1:
                        i = add(i,first+h)
                    else:
                        prev,i = i,fresh(tap.bit(word,i))
                        copy(prev,i)
                terms.append(i)
            i = total(terms)
            assert tap.bit(word,target) == tap.bit(word,i)
            copy(i,target)
        pairs = {}
        for a,b in combinations(range(1,7),2):
            i = fresh(tap.bit(word,a)&tap.bit(word,b))
            pairs[a,b] = i
            clauses.extend(tap.product_gate(i,a,b,pad))
        for row in tap.constraints(6,tap.X):
            assert (0,0) not in row
            i = total([j if not h else pairs[h,j] for h,j in row])
            clauses.extend(tap.ternary((-i,),pad))
        assert count<=pad
        for i in range(count+1,pad+1):
            clauses.extend(tap.ternary((-i,),pad))
        assert all(len(set(map(abs,c)))==3 and any(tap.bit(word,t) for t in c)
                   for c in clauses)
        return clauses, word, z0, count

    with patch.object(tap, "make_source", source), patch.object(tap, "PAD", pad):
        builder, true, fields = tap.build(tap.generator(), seed=742)
    size, rows = builder.full()
    permutation, renamed = tap.rename(size, rows, Random(2017))
    # Only the generation check sees the true extensions. The measurement
    # score operates before this check and needs no hidden circuit names.
    x,y = (tap.relabel(v,permutation) for v in builder.pair(true))
    assert x!=y and tap.satisfied(renamed,x,y)
    assert all(len(set(map(abs,c)))==3 for c in renamed)
    positions = [abs(permutation[builder.tags[i,i]]) for i in range(8)]
    change = tap.packed(x^y,positions)
    assert change==fields[true&63][(true>>6)&3] and change.bit_count()==4
    print("signed sites, clauses, real endpoint change",size,len(renamed),change)


if __name__=="__main__":
    result = check()
    print("true address", result[-1])
    if "--print" in sys.argv:
        signed_pair(*result)
