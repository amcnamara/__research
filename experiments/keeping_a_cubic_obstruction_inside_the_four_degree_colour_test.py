"""A finite dynamic PC obstruction carried by an arbitrarily long strip.

Each monomial in the Boolean quotient is encoded by a mask of variables.
An equation is the vanishing of the XOR of the listed monomials.
"""
from itertools import combinations
from collections import Counter

import reading_imported_binary_rows_on_a_cyclic_colour_cut as H
from reading_imported_binary_rows_on_a_cyclic_colour_cut import G

ZERO = frozenset()
ONE = frozenset([0])


def bit(i):
    return frozenset([1<<i])


def mul(a,b,*rest):
    c = set()
    for x in a:
        for y in b:
            c ^= {x|y}
    return mul(frozenset(c),*rest) if rest else frozenset(c)


class Space:
    def __init__(self,n,d):
        self.n = n
        self.mons = [sum(1<<j for j in I) for k in range(d+1)
                     for I in combinations(range(n),k)]
        self.place = {v:i for i,v in enumerate(self.mons)}
        self.pivot = {}
        self.queue = []
        self.smaller = sum(m.bit_count()<d for m in self.mons)

    def encode(self,a):
        return sum(1<<self.place[x] for x in a)

    def reduce(self,v):
        while v and v.bit_length() in self.pivot:
            v ^= self.pivot[v.bit_length()]
        return v

    def contains(self,a):
        return self.reduce(self.encode(a))==0

    def products(self,v):
        supp = []
        while v:
            b = v&-v
            supp.append(self.mons[b.bit_length()-1])
            v ^= b
        for j in range(self.n):
            w = 0
            for m in supp:
                w ^= 1<<self.place[m | (1<<j)]
            yield w

    def include(self,v):
        v = self.reduce(v)
        if v:
            i = v.bit_length()
            self.pivot[i] = v
            if i<=self.smaller:
                self.queue.append(v)

    def close(self,rows):
        for row in rows:
            self.include(self.encode(row))
        while self.queue:
            for v in self.products(self.queue.pop()):
                self.include(v)
        # Verify closure again directly on the final filtered basis.
        for i,f in self.pivot.items():
            if i<=self.smaller:
                assert all(not self.reduce(v) for v in self.products(f))
        assert all(self.contains(f) for f in rows)
        assert not self.contains(ONE)


def strip(h):
    # Columns are 1,...,h with h followed by 1. Row h is absent.
    rows = []
    for j in range(h-1):
        y,z = bit(2*j),bit(2*j+1)
        rows.append((ONE^y^z,y,z))
    return rows


def cols(h,k):
    return [1+(j%((1<<k)-1)) for j in range(h)] if k else [0]*h


def close(h,k,d):
    R = strip(h)
    Q = [[] for _ in range(h)]
    for i,row in enumerate(R):
        for j,x in enumerate(row):
            Q[(i+j)%h].append(x)
    rows = [mul(a,b) for r in R+Q for a,b in combinations(r,2)]
    D = [ONE^H.add(r) for r in Q]
    for t in range(k):
        rows.append(H.add(f for f,u in zip(D,cols(h,k)) if u>>t&1))
    P = Space(2*(h-1),d)
    P.close(rows)
    return P,D


def stretch(F,k,seed,B,D):
    h = len(F[0])
    assert h>=15 and k<=(h+1).bit_length()-1
    T,a,b = G.enlarged(F)
    C,K = G.transformed(G.printed_rows(len(T)//3,T),G.Random(seed))
    key = K[3*a+1]
    M = G.RainbowSource(C)
    data, = H.strips(M,key)
    order = {K[3*e+1]:e for e in range(len(T))}
    public = [order[t] for t in H.signed_names(M)]
    aa,bb,_,W,Z = data
    assert (public[aa],public[bb])==(a,b)
    # Each paired surplus row receives its own literal or affine form,
    # using the order found in the signed input, in either direction.
    R = strip(15)
    p = R[-1][2]
    R.extend([(ZERO,ONE^p,p)]*(h-15))
    word = {3*h:ONE,3*h+1:ZERO,3*h+2:ZERO}
    for row,r in zip(W,R):
        for e,v in zip(row,r):
            assert public[e]%4==0
            word[public[e]//4] = v
    assert set(word)==set(range(3*h,6*h))
    live = {}
    left = {i:ONE for i in range(h)}
    for i in range(h):
        for j,f in enumerate(F):
            e = 3*i+j
            if f[i]==F[0][0]:
                word[e] = ZERO
            else:
                u = B.n+e
                live[u] = (i,f[i])
                left[i] ^= bit(u)
                word[e] = bit(u)
    pure = set(left.values())
    images = {}
    for e in range(12*h):
        v = word[e%(6*h)]
        for j,w in enumerate((v,v,ONE^v,ZERO)):
            images[4*e+j] = w
    assert images[a]==ONE and not images[b]
    names = {}
    for e,v in images.items():
        for j,f in enumerate((v,ONE^v,ONE^v)):
            l = K[3*e+1+j]
            names[abs(l)] = f^(ONE if l<0 else ZERO)
    names[len(K)+1] = names[len(K)+2] = ZERO

    def collision(m):
        ids = []
        m >>= B.n
        while m:
            x = m&-m
            ids.append(live[B.n+x.bit_length()-1])
            m -= x
        return any(u==i or v==j for (u,v),(i,j) in combinations(ids,2))

    def check(poly):
        assert all(m.bit_count()<=3 for m in poly)
        residue = frozenset(m for m in poly if not collision(m))
        assert residue in pure or B.contains(residue)

    ordered = list(Z)[1:]+list(Z)[:1]
    vacancies = [ONE^H.add(images[public[e]] for e in Z[u]) for u in ordered]
    assert vacancies==D+[ZERO]*(h-15)
    for t in range(k):
        check(H.add(d for d,c in zip(vacancies,cols(h,k)) if c>>t&1))
    for row in G.force(C,key):
        check(mul(*(names[abs(l)]^(ONE if l>0 else ZERO) for l in row)))
    for i in range(3):
        for row in G.buckets(T,range(len(T)),i).values():
            if i<2:
                check(ONE^H.add(images[e] for e in row))
            for u,v in combinations(row,2):
                check(mul(images[u],images[v]))
    assert all(mul(x,x)==x for x in names.values())
    print('block, bits, seed, names, clauses',h,k,seed,len(names),len(C)+4,flush=True)


def main():
    for h in range(5,12):
        for d in (2,3,4):
            B,D = close(h,0,d)
            target = [B.contains(mul(u,v)) for u,v in combinations(D,2)]
            assert all(x==(d==4) for x in target)
    for k in (2,3,4):
        B,D = close(15,k,3)
        assert len(B.pivot)=={2:1954,3:2227,4:2467}[k]
        print('rank, filtered counts, columns',k,sorted(Counter(
            B.mons[i-1].bit_count() for i in B.pivot).items()),len(B.mons))
        for seed in (37,38):
            stretch(G.duads(),k,seed,B,D)
            stretch(G.old.pattern(30),k,seed,B,D)
            if k==4:
                stretch(G.old.pattern(31),5,seed,B,D)


if __name__=='__main__':
    assert __debug__
    main()
