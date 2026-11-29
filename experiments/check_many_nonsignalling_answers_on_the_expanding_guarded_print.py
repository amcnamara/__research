"""Check affine law projection and project three actual parties through a guarded five-occurrence print."""

from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from random import Random

from check_magic_square_rows_in_the_folded_pivot_test import (
    UNIT, ZERO, atoms, guarded, scope_and_missing, square_contexts,
)
from expanding_the_clause_walk_by_rewiring_unused_helpers import split_occurrences_on_expander
from local_parity_laws_for_many_clause_responders import affine_sample, row_basis, short_relations


def affine_controls():
    rng=Random(73302)
    tests=0
    for n in range(3,9):
        for _ in range(35):
            point=rng.randrange(1<<n)
            rows=[(m,(m&point).bit_count()%2) for m in rng.sample(range(1,1<<n),n)]
            sites=rng.randrange(1<<n)
            law=row_basis(rows,sites)
            expected={x&sites for x in range(1<<n) if all((x&d).bit_count()%2==b for d,b in rows)}
            actual={x for x in range(1<<n) if x&~sites==0 and all((x&d).bit_count()%2==b for d,b in law)}
            assert expected==actual and affine_sample(sites,law,rng) in actual
            found=short_relations(rows,sites,3)
            literal=[]
            for t in range(1,4):
                for take in combinations(rows,t):
                    d=b=0
                    for v,w in take:
                        d^=v
                        b^=w
                    if not d&~sites:
                        literal.append((d,b))
            assert found==row_basis(literal)
            tests+=1
    return tests


def dense_signed_checks():
    n=12
    rng=Random(730)
    layers=[]
    for _ in range(12):
        perm=list(range(n))
        rng.shuffle(perm)
        layers.extend((sum(1<<v for v in perm[i:i+3]),rng.randrange(2)) for i in range(0,n,3))
    assert len(layers)==4*n
    optimum=min(sum((x&d).bit_count()%2!=b for d,b in layers) for x in range(1<<n))
    assert optimum>=n//2
    # Exact rational certificates for the estimates using e<3.
    assert 12**3*F(9,5)**5*F(5,3)**9<150**3
    assert 8*F(3,4)**8<F(81,100)
    return len(layers),optimum


def cubic_torus(side):
    edges=[]
    def vertex(i,j,k):
        return 2*((i%side)*side+j%side)+k
    for i,j in product(range(side),repeat=2):
        h,v=vertex(i,j,0),vertex(i,j,1)
        edges.extend(((h,v),(h,vertex(i+1,j,0)),(v,vertex(i,j+1,1))))
    touch=defaultdict(list)
    for e,(a,b) in enumerate(edges,1):
        touch[a].append(e)
        touch[b].append(e)
    raw=[]
    for v,group in sorted(touch.items()):
        for pattern in product((0,1),repeat=3):
            if sum(pattern)%2 != int(v==0):
                raw.append(tuple(-e if bit else e for e,bit in zip(group,pattern)))
    return edges,raw


def giant_law(edges,sites):
    size=1+max(max(edge) for edge in edges)
    adj=[[] for _ in range(size)]
    for e,(a,b) in enumerate(edges,1):
        if not sites&(1<<e):
            adj[a].append(b)
            adj[b].append(a)
    where={}
    parts=[]
    for v in range(size):
        if v in where:
            continue
        number=len(parts)
        where[v]=number
        stack=[v]
        part=[]
        while stack:
            z=stack.pop()
            part.append(z)
            for w in adj[z]:
                if w not in where:
                    where[w]=number
                    stack.append(w)
        parts.append(part)
    giant=max(range(len(parts)),key=lambda i:len(parts[i]))
    if 2*len(parts[giant])<=size:
        return None
    boundary=[0]*len(parts)
    for e,(a,b) in enumerate(edges,1):
        boundary[where[a]]^=1<<e
        boundary[where[b]]^=1<<e
    return row_basis([(boundary[i],int(0 in part)) for i,part in enumerate(parts) if i!=giant])


def gate_semantics(raw):
    # A helper reads up to three source bits. Store its literal prefix with each square bit fixed at zero.
    n=max(abs(v) for row in raw for v in row)
    functions=[None]+[("bit",(v,)) for v in range(1,n+1)]
    for row in raw:
        functions.extend([("zero",())]*9)
        for _,parity,_,_ in square_contexts():
            for missing in product((0,1),repeat=3):
                if sum(missing)%2!=parity:
                    functions.extend((("prefix",tuple(row[:2])),("prefix",tuple(row)),
                                      ("zero",()) if missing[0] else ("prefix",tuple(row))))
    return functions


def printed_laws():
    edges,raw=cubic_torus(4)
    primitive=guarded(raw,square_contexts())
    funcs=gate_semantics(raw)
    assert len(funcs)==len(primitive.ops)
    old,groups=split_occurrences_on_expander(primitive.rows)
    R=len(primitive.rows)
    by_clone={z:v for v,names in groups.items() for z in names}
    inc=defaultdict(list)
    ops=[UNIT]*(6*R+1)
    for z,v in by_clone.items():
        ops[z]=primitive.ops[v]
    for i,row in enumerate(old):
        scope,bad=scope_and_missing(row)
        assert atoms(tuple(ops[v] for v in scope))[bad]==ZERO
        for v in scope:
            inc[v].append(i)
    assert set(map(len,inc.values()))=={5}
    def dependencies(r):
        if r<R:
            return sum(1<<abs(v) for v in raw[r//96])
        if r>=7*R:
            return 0
        _,args=funcs[by_clone[abs(old[r][0])]]
        return sum(1<<abs(v) for v in args)
    def bit(z,x):
        if z>3*R:
            return 0
        kind,args=funcs[by_clone[z]]
        if kind=="zero":
            return 0
        if kind=="bit":
            return x>>args[0]&1
        return int(not any(bool(x&(1<<abs(lit)))==(lit>0) for lit in args))
    rng=Random(30504)
    covered=restrictions=tried=0
    for t in range(500):
        qs=[tuple(rng.randrange(R if t%4==0 else len(old)) for _ in range(3))]
        common=tuple(abs(rng.choice(old[r])) for r in qs[0])
        for j in (1,2):
            qs.append(tuple(rng.choice(inc[v]) for v in common) if t%3 else
                      tuple(rng.randrange(len(old)) for _ in range(3)))
        need=[]
        for q in qs:
            v=0
            for r in q:
                v|=dependencies(r)
            need.append(v)
        whole=need[0]|need[1]|need[2]
        law=giant_law(edges,whole)
        tried+=1
        if law is None:
            continue
        for mask in range(1,7):
            sub=0
            for i in range(3):
                if mask&(1<<i):
                    sub|=need[i]
            assert row_basis(law,sub)==giant_law(edges,sub)
            restrictions+=1
        x=affine_sample(whole,law,rng)
        for q in qs:
            for r in q:
                assert any(bit(abs(v),x)==(v>0) for v in old[r])
                if r<R:
                    assert any(bool(x&(1<<abs(v)))==(v>0) for v in raw[r//96])
        covered+=1
    assert covered>450
    return len(raw),len(old),tried,covered,restrictions


if __name__=="__main__":
    print("Affine projection, connected enumeration and exhaustive tests",affine_controls())
    print("Literal 12-layer signed gap and enumerated minimum",dense_signed_checks())
    print("Guarded expanding print, three-device tuples and no-signalling equalities",printed_laws())
