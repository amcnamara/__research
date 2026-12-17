"""Intersection sorting, disagreement compression and signed readings.

--print also checks the two full words in the reduced signed generator.
"""
from fractions import Fraction
from itertools import product
from random import Random
from sys import argv
from unittest.mock import patch

import numpy as np

from paying_for_one_direction_of_a_planted_clause_test import (
    admissible, bit, folded, project, signed_pair, signs, table, tap)


def graph(a):
    return frozenset(x + 4*bit(a & x) + 8*bit((a >> 2) & x) for x in range(4))


def dim(space):
    t = len(space).bit_length()-1
    assert len(space) == 1 << t
    return t


def ranks():
    # D=2, four independent bits. Fixed column strategies include all
    # 16^4 binary 2-by-2 choices, with no commutation requirement.
    G = list(map(graph, range(16)))
    I = 9
    wins = np.array([[dim(G[a] & G[b]) for a in range(16)]
                     for b in range(16)], dtype=np.int16)
    best = []
    for first in range(16):
        B = np.array([(first,)+k for k in product(range(16),repeat=3)])
        val = np.zeros(len(B),dtype=np.int16)
        for s in range(16):
            targets = B ^ np.array([I*((s>>i)&1) for i in range(4)])
            val += wins[targets].sum(axis=1).max(axis=1).astype(np.int16)
        best += list(map(int,val))
    e = sum(abs(2*s.bit_count()-4) for s in range(16))
    assert max(best)==16*4+e==best[0]
    print("game strategies, total bound, tight cases, correlation",
          len(best),max(best),best.count(max(best)),Fraction(e,16*4))

    def sweep(maps,questions):
        L = [G[a] for a in maps]
        score = []
        for j in range(5):
            v = []
            for i in range(4):
                v.append(sum(int(s>>i&1)*dim(L[s]) if i < j else
                             dim(L[s] & G[questions[i] ^ (I*((s>>i)&1))])
                             for s in range(16)))
            if score:
                assert all(x<=y for x,y in zip(score[-1],v))
            score.append(v)
            assert sum(map(dim,L))==32
            if j<4:
                for s in range(16):
                    t = s | (1<<j)
                    if t != s:
                        P,Q = L[s],L[t]
                        L[s],L[t] = P&Q, frozenset(x^y for x in P for y in Q)
        assert sum(score[-1])<=max(best)
        return score

    path = sweep([(5*x+x*x//3)%16 for x in range(16)], [3,6,7,14])
    tight = sweep([I*int(s.bit_count()>2) for s in range(16)],[0]*4)
    assert sum(tight[0])==max(best)
    print("four stages",path,"tight",tight[0])


def inv(A):
    n = len(A)
    W = np.column_stack([A,np.eye(n,dtype=np.uint8)])
    for j in range(n):
        k = j+int(np.flatnonzero(W[j:,j])[0])
        W[[j,k]] = W[[k,j]]
        cols = np.flatnonzero(W[:,j])
        W[cols[cols!=j]] ^= W[j]
    assert np.array_equal(W[:,:n],np.eye(n))
    return W[:,n:]


def rank(A):
    rows = {}
    for row in A:
        a = int.from_bytes(np.packbits(row),"little")
        while a:
            j = a.bit_length()
            if j in rows:
                a ^= rows[j]
            else:
                rows[j] = a
                break
    return len(rows)


def fiber(a):
    # Majority on five bits. All monomials to degree two. Keep degree
    # at most one on the compressed side of multiplication.
    pts = np.array([x for x in range(32) if (x.bit_count()>=3)==a])
    basis = sorted([x for x in range(32) if x.bit_count()<=2],key=int.bit_count)
    A = ((pts[:,None]&basis)==basis).astype(np.uint8)
    return pts,A[:,:6],inv(A)[:6,:]


def compress():
    # x has two groups and y has one. The two allowed summands are
    # high-degree functions on opposite sides. No common row is low.
    F = list(map(fiber,[0,1]))
    mat,counts = {},{}
    for p,q,v in product(range(2),repeat=3):
        a,b,c = F[p],F[q],F[v]
        X = a[0][:,None,None] + 32*b[0][None,:,None]
        Y = c[0][None,None,:]
        A = (Y & 1) * ((X & 7)==7) ^ ((Y>>4)&1) * ((X & 96)==96)
        B = (X & 1) * ((Y & 3)==3) ^ ((X>>6)&1)*((Y & 19)==19)
        left,right = [np.kron(np.kron(a[j],b[j]),c[j]) for j in (2,1)]
        for name,term in (("A",A),("B",B),("total", A ^ B ^ (p,q)[v])):
            key = (name,p,q) if name=="A" else ((name,v) if name=="B" else (name,p,q,v))
            value = (left @ (right * term.reshape(-1,1).astype(np.uint8))) & 1
            assert np.array_equal(mat.setdefault(key,value),value)
        M = mat["total",p,q,v]
        assert np.array_equal(M,mat["A",p,q] ^ mat["B",v] ^
                              ((p,q)[v]*np.eye(216,dtype=np.uint8)))
        r = rank(M)
        actual = int((A ^ B ^ (p,q)[v]).sum())
        assert r<=actual
        counts[p,q,v]=(r,actual)
    compressed,actual = map(sum,zip(*counts.values()))
    assert compressed >= 216*8//4
    print("eight fiber disagreement ranks",list(counts.values()),
          "total",compressed,actual)

def high(a):
    return int((a&7).bit_count()>=2)


def actual(x,y):
    # The first two sets of six majority bits give 12 candidate bits.
    # The last majority selects the active set. Retain twelve distinct
    # cross coordinates and all other old positions.
    word,clauses = x ^ (y<<36),[]
    for i in range(39):
        a,b,c = (1 << ((i+j)%39) for j in range(3))
        clauses.extend((a|b|c,(a & ~word)|j) for j in table([b,c]))
    for j in range(13):
        c = 1 << (39+j)
        word |= c*high(word>>(3*j))
        for v in (3,5,6):
            a = v<<(3*j)
            clauses.extend([(a|c,a),(a|c,c)])
    for j in range(12):
        a,b,c = (1<<(39+j)),1<<51,1<<(52+j)

        def selected(s):
            return bool(s&a) and bool(s&b)==(j>=6)
        word |= c*selected(word)
        clauses.extend((a|b|c,s) for s in table([a,b,c]) if bool(s&c)!=selected(s))
    assert all(d.bit_count()==3 and (word & d)!=bad for d,bad in clauses)
    assert word>>52 == ((word>>39)&(4032 if high(y) else 63))
    return word,clauses


def read():
    rng = Random(617)
    primary = rng.getrandbits(53)
    aux = [rng.getrandbits(53) ^ (1<<(53+i)) ^ (1<<(64-i)) for i in range(4)]
    shifts = [(b>>53) for b in table(aux)]
    assert len({s&63 for s in shifts})==len({s>>6 for s in shifts})==16
    # Fixed local part and all cross coefficients. Even choosing the
    # best parity after these coefficients, a prescribed cell is lost
    # on one quarter. Subtracting all non-cross terms is local.
    both,some,total = 0,0,0
    rates = []
    for u in range(4096):
        def live(v):
            w = u ^ shifts[v]
            return int(bool(w&63))+int(bool(w&4032))
        v = min(range(16),key=live)
        some += live(v)<2
        both += live(v)==0
        w = u ^ shifts[v]
        # Predict the first cell or the zero cell. The remaining
        # nonzero linear form averages to zero on uniform majorities.
        guess = (w&63) if live(v)==2 else 0
        score = int(not ((w&63)^guess)) + int(not ((w&4032)^guess))
        total += score
        rates.append((v,guess))
    assert both==16 and some==1792
    assert total==4096+16
    print("4096 selectors, some or both lost, corrected true vs fair",
          some,both,Fraction(total,8192),0)
    x,y = 0xF23BE7815,5
    old,clauses = actual(x,y)
    active = (old>>39)&4095

    def observation(P,z,v,guess):
        linear = (P^table(aux)[v])&((1<<53)-1)
        # Read the two local pin sets, without consulting the true
        # challenge or a cross gate.
        return signs((linear&1) ^ ((linear>>1)&x) ^
                     ((linear>>37)&(y+(active<<3)+(high(y)<<15))) ^
                     (v&z) ^ (guess&active))
    W = 2*old+1
    rate = 0
    for u,(v,guess) in enumerate(rates):
        P = primary ^ (u<<53)
        z = project(aux,W)
        sign = observation(P,z,v,guess)
        value = sign * signs(P & W)
        assert value==signs(((u^shifts[v]) & (old>>52)) ^ (guess&active))
        rate += value
        assert sum(signs(first)*sign for first in (0,1))==0
    print("one fixed input, pins, old clauses, signed rate",x,y,len(clauses),
          Fraction(rate,4096))
    P = primary ^ (71<<53)
    parts = []
    for a in [P]+aux:
        rows = [rng.getrandbits(65) for _ in range(4)]
        parts.append(rows+[a ^ table(rows)[-1]])
    z = project(folded(parts),W)
    assert z==project([P]+aux,W) and rates[71][0]==7
    print("one print, challenge, parity and address",71,rates[71][0],z)
    if "--print" in argv:
        with patch.object(tap,"generator",admissible):
            signed_pair(clauses,64,old,parts,z)


if __name__ == "__main__":
    ranks()
    compress()
    read()
