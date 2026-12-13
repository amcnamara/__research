"""Compare public pivot choices, then verify both original address calls."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import prod

import numpy as np

from check_protected_offsets_by_full_binary_prism_tensors import gate_space
from check_a_majority_of_misleading_prism_syndrome_layers import rows_of, syndrome
from check_public_pairs_after_omitting_one_binary_form import build, decoder, mask
from check_first_contractions_on_public_and_verified_prism_tables import words, tensor
from extracting_a_selection_from_a_verified_public_syndrome_pair import power, weight
from near_uniform_protected_syndromes_by_affine_sampling import contraction
from sparse_public_pivots_for_a_first_verified_prism_pair import (
    features, local_pivot, low_rank_descent, public_word, small_rank, zero_first,
)
from verifying_a_public_pair_without_a_supplied_lift import split, verify_pair, xor


def public_tables(model, dec, rows, shift):
    """Form the printed syndrome of each basis tensor. Discard repeated equations."""
    columns = []
    for i,j in [(1,0),(2,1),(0,2)]:
        dense = dec.affine.encode(dec.affine.outer.words[i,j])
        bits = np.frombuffer(model.lift(mask(dense)),dtype=np.uint8)
        columns.append(syndrome(rows,bits))
    patterns = set(zip(*columns,shift,strict=True))
    return {(a,b,c) for a,b,c in product((0,1),repeat=3)
            if all((a*x+b*y+c*z)%2==d for x,y,z,d in patterns)}


def paired_control():
    dec = decoder()
    for sign in range(2):
        model = build(dec, sign, False)[0]
        rows = rows_of(model)
        shift = bytearray(model.size)
        for i in model.ones:
            shift[i]=1
        tables = public_tables(model, dec, rows, shift)
        assert tables=={(0,0,1),(1,0,0)}
        print("public candidates", sign, model.size, model.t, sorted(tables),flush=True)
        for first in (0,2):
            i,j,k=min(tables,key=lambda z:z[first])
            dense=dec.affine.encode(dec.affine.outer.words[i+2*j,j+2*k])
            word=split(model,[t for t,x in enumerate(dense) if x])
            address=syndrome(rows,np.frombuffer(word,dtype=np.uint8))
            ok,l,r=verify_pair(model,dec,shift,address)
            other=xor(model.lift(mask(dense)),word)
            assert ok and (l[0]^r[0])==sign^(first==2)
            assert (sum(dense),sum(word),sum(other)) == (
                (1056,270336,306240+2*sign) if first==0 else (1280,327680,371202-2*sign))
            print("priority, support, prices, calls",first,sum(dense),sum(word),
                  sum(other),ok,l,r,flush=True)

def raw(groups,conflict,d,reverse,forbid=()):
    """Unsubstituted square-free moments, even at the very last degree."""
    n = sum(map(len,groups))
    bad = {p for g in groups for p in combinations(g,2)}
    bad.update((i,j) for i,j in combinations(range(n),2) if conflict(i,j))
    sizes = range(d,0,-1) if reverse else range(1,d+1)
    supports = [s for r in sizes for s in combinations(range(n),r)
                if not any(p in bad for p in combinations(s,2))]
    pos = {s:i for i,s in enumerate([()]+supports)}
    pivots = {}
    def add(z):
        while z:
            i = z.bit_length()-1
            if i not in pivots:
                pivots[i] = z
                return
            z ^= pivots[i]
    for s in pos:
        if any(x in forbid for x in s):
            add(1<<pos[s])
        if len(s)==d:
            continue
        for g in groups:
            z = 1<<pos[s]
            for j in g:
                w = tuple(sorted(set(s+(j,))))
                if w in pos:
                    z ^= 1<<pos[w]
            add(z)
    if 0 in pivots:
        return None
    t = 1
    for i,r in sorted(pivots.items()):
        if (r&t).bit_count()&1:
            t |= 1<<i
    live = {s for s,i in pos.items() if (t>>i)&1}
    col = {s[0] for s in live if len(s)==1}
    pure = (len(col)==len(groups) and not any(i in col and j in col for i,j in bad)
            and all((s in live)==(set(s)<=col) for s in pos))
    return pure,min(col),len(pos),len(pos)-len(pivots)-1,len(live)


def raw_cases():
    for reverse in [False,True]:
        for sign in [1,-1]:
            args = gate_space([tuple(sign*i for i in row) for row in ((1,2,3),(4,5,6))])
            result = raw(*args,3,reverse)
            assert result==(sign==1,1,1178,104,93 if sign==1 else 165 if reverse else 261)
            print("unsubstituted",reverse,sign,result)
        gs = [(0,1)]+[tuple(range(j*4+2,(j+1)*4+2)) for j in range(4)]
        def conflict(i,j):
            a,b = (i-2)%4,(j-2)%4
            if i<2:
                return i!=int(b!=3)
            return (a==3)!=(b==3) or a==b!=3
        assert raw(gs,conflict,2,reverse)==(False,1,77,15,28)
        assert raw(gs,conflict,2,reverse,(1,))==(True,0,77,6,16)
        print("pigeon elimination, pin",reverse,28,16)


def product_pivots(domains,d,reverse,records_first):
    """Literally evaluate the coordinate functionals on all product states."""
    grid = list(product(*(range(len(domain)) for domain in domains)))
    sizes = range(min(d,len(domains)),0,-1) if reverse else range(1,min(d,len(domains))+1)
    cols = [features(domain,records_first) for domain in domains]
    def coordinates():
        for r in sizes:
            for cells in combinations(range(len(domains)),r):
                for forms in product(*(cols[i] for i in cells)):
                    yield sum(1<<j for j,x in enumerate(grid)
                              if all(f>>x[i]&1 for i,f in zip(cells,forms,strict=True)))
    got = zero_first((1<<len(grid))-1,coordinates())
    local = [local_pivot(domain,records_first) for domain in domains]
    # At d below the number of cells, compare only observed moments.
    want = sum(1<<j for j,x in enumerate(grid)
               if all(domains[i][a] in local[i] for i,a in enumerate(x)))
    assert all(((want^got)&p).bit_count()%2==0 for p in coordinates())
    return want.bit_count()


def pivot_checks():
    cells = list(product((0,1),repeat=2))
    domains = [tuple(t for t in cells if t!=f) for f in cells]
    calls = 0
    for k in (2,3):
        for pattern in product(range(4),repeat=k):
            for rev,first in product((False,True),repeat=2):
                ds = tuple(domains[i] for i in pattern)
                assert product_pivots(ds,2,rev,first)==(1 if first else 3**pattern.count(3))
                calls += 1
    print("raw product pivot sweeps",calls)

def cube_trials():
    hits = Counter()
    for d in range(2,5):
        states = words(3)
        for mask_word in range(1,256):
            table = tensor([x for i,x in enumerate(states) if mask_word>>i&1],d)
            if not table:
                continue
            a = small_rank(table,3)
            if a is not None:
                assert all(((a>>(2*i))&3) in (1,2) for i in range(3))
                hits["rank stop"] += 1
            # One free bit per label pair plus the common total.
            axis = Counter(i|j|k|h for i in (0,2) for j in (0,8) for k in (0,32)
                           for h in (0,1))
            a = low_rank_descent(table,axis,3)
            if a is None:
                assert weight(table,axis)*2**(d*(d+1)//2) >= (
                    len(axis)**d * prod(2**r-1 for r in range(1,d+1)))
                hits["priced failure"] += 1
            else:
                assert all(((a>>(2*i))&3) in (1,2) for i in range(3))
                hits["returned"] += 1
    print("uniform-axis descents",dict(hits))


def packed_states(n):
    return [tuple(3*j+v for j,v in enumerate(x)) for x in product(range(3),repeat=n)]


def code_masks(n,s):
    # Keep state 2, give both other alternatives the same nonzero name.
    return [7 ^ sum(3<<(3*j) for j in range(n) if (j+1)>>i&1) for i in range(s)]


def sharpness():
    for n,s in ((1,1),(2,1),(3,1),(3,2),(4,2),(7,3)):
        states = packed_states(n)
        forms = code_masks(n,s)
        if n<=4:
            table = tensor(states,s+2)
            for v in forms:
                table = contraction(table,v)
            result = power(table)
        else:
            selected = (x for x in states if all(sum((v>>j)&1 for j in x)%2 for v in forms))
            result = power(tensor(selected,2))
        if n<1<<s:
            assert result == sum(4<<(3*j) for j in range(n))
        else:
            assert result is None
        print("literal code test",n,s,bool(result))
    # All binary contractions at and just beyond the first sharp cutoff.
    for n in (1,2,3):
        table = tensor(packed_states(n),3)
        hits = sum(power(contraction(table,f)) is not None for f in range(1<<(3*n)))
        assert bool(hits)==(n==1)
        print("all binary forms",n,hits,1<<(3*n))


def source(n, unsat=False):
    yield from ((-1,a,b) for a in (2,-2) for b in (3,-3))
    for k in range(n):
        yield 1,-(2*k+4),-(2*k+5)
    if unsat:
        yield from [(1,4,5),(1,4,-5),(1,-4,5)]


def first_address():
    d = 20
    p = prod((1-F(1,2**j))*F(63,64) for j in range(1,d+1))
    c = F(63,64)*649*p/(1+2*649*p)
    assert p>F("0.21076") and c>F(49,100)
    assert (c-F(239,1000))/2 > F(3201,25600)
    for k in [1,2,3,4,10,18]:
        n = 1<<k
        answer,codes = public_word(source(n-1),order=k+2)
        assert len(codes)==n-1 and len(set(codes.values()))==n-1
        assert min(codes.values())==1 and max(codes.values())==n-1
        assert public_word(source(n),order=k+2) is None
        answer,codes = public_word(source(n),records_first=True,order=k+2)
        assert not codes and len(answer)==3+2*n
        assert public_word(source(n,True),records_first=True,order=k+2) is None
    print("order 20 cutoff, p, c",n-1,n,float(p),float(c),flush=True)


if __name__=="__main__":
    raw_cases()
    pivot_checks()
    cube_trials()
    sharpness()
    first_address()
    paired_control()
