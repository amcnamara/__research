"""Challenge both rank directions and a change in the quantifier on queries."""
from collections import Counter
from fractions import Fraction as F
from itertools import product

from check_every_small_affine_pin_on_a_diluted_prism_cut import flats
from check_measured_examples_at_every_small_matching_cut_address import equations
from projecting_the_matching_counts_or_hiding_a_parity_embedding import (
    combine, fits, independent, lifted_example, parity, project, projected_cell, simulated_cell,
)


def population(n,s):
    return tuple((y,parity(y,s)^e) for y in range(1<<n) for e in (0,0,1))


def finite_mle(width,examples):
    return max(range(1<<width),key=lambda s:sum(parity(x,s)==y for x,y in examples))


def actual(S,a,d):
    return sum((x!=0)+(parity(x,a)==d) for x in S)


def universal():
    stats=Counter()
    m=4
    frames=[(S,equations(S,m)) for S in flats(m)]
    for a in range(1<<m):
        if a.bit_count()<m//2:
            continue
        example=population(m,a)
        for S,rows in frames:
            if S:
                H = tuple(r for r,_ in rows)
                counts=Counter((project(x,H),y) for x,y in example)
                candidates=[s for s in range(1<<len(H)) if combine(s,H)==a]
                if candidates:
                    c,=candidates
                    assert all(counts[x,y]*(1<<len(H))==
                               (1<<m)*(1+int(parity(c,x)==y))
                               for x,y in product(range(1<<len(H)),range(2)))
                    stats["inside"]+=1
                else:
                    assert all(counts[x,0]==counts[x,1] for x in range(1<<len(H)))
                    stats["fair"]+=1
            for v in (0,1,3,6,9,15):
                result=projected_cell(m,rows,v,[(example,example)],finite_mle)
                assert result==actual(S,a,parity(a,v))
                stats["queries"]+=1
    print("Projection all four-bit supports and cells",stats,flush=True)


def images(m):
    # All ordered independent pairs of columns.
    for x in range(1,1<<m):
        for y in range(1,1<<m):
            if x!=y:
                yield x,y


def caller():
    m=4
    V=tuple(images(m))
    secret=1
    examples=population(2,secret)
    stats=Counter()
    assert [s for s in range(4) if fits(s,examples)]==[secret]
    for a in (5,15):
        for S in flats(m):
            if not S or len(S)<4:
                continue
            rows=equations(S,m)
            H=tuple(r for r,_ in rows)
            bad=0
            for R in V:
                # z is uniquely determined after conditioning on the true
                # ambient support. The possible images still have equal mass.
                z=a^combine(secret,R)
                for j in range(2):
                    d=(secret>>j)&1
                    k,flag=simulated_cell(m,rows,R,z,j,examples)
                    assert flag==(not independent(R,H))
                    bad+=flag
                    stats["tests"]+=1
                    if flag:
                        stats["wrong"]+=k!=actual(S,a,d)
                        continue
                    assert k==actual(S,a,d)
                    if len(H)<=1:
                        law=Counter(lifted_example(m,rows,R,z,j,e,t)
                                    for e in examples
                                    for t in range(1<<(m-2-len(H))))
                        assert all(law[x,b]==1+(parity(x,a)^d==b)
                                   for x in S for b in range(2))
                        assert sum(law.values())==3*len(S)
                        stats["samples"]+=1
                    stats["good"]+=1
            good = (16-(1<<len(H)))*(16-(2<<len(H)))
            assert bad==2*(len(V)-good)
        # No fixed address was needed to fail on the whole table. This
        # address is chosen using the image R, which is private in the proof.
        for R in V:
            z=a^combine(secret,R)
            S={x for x in range(1<<m) if not parity(a,x) and not parity(R[0],x)}
            k,flag=simulated_cell(m,((a,0),(R[0],0)),R,z,0,examples)
            assert flag and k!=actual(S,a,1)
            stats["exposed"]+=1
    print("Private embedding and deliberately revealed address",stats,flush=True)


def angle():
    # Uniform superposition on the two equations a.X=0 and l.X=0.
    # The sign is one. A mismatched answer writes an orthogonal value.
    m=8
    a=0b11101100
    example=population(2,1)
    # Count images that fail each fixed query using the exact incidence
    # law on all ordered pairs. Also simulate selected full superpositions.
    size=(2**m-1)*(2**m-2)
    mismatch=F(0)
    for l in range(1<<m):
        dim=1 if l in (0,a) else 2
        good=(2**m-(1<<dim))*(2**m-(2<<dim))
        mismatch+=F(size-good,size*(1<<m))
    assert mismatch<=F(3*3,255)
    for R in ((1,2),(a,2),(a^1,1),(71,237)):
        wrong=0
        for l in range(1<<m):
            k,flag=simulated_cell(m,((a,0),(l,0)),R,a^R[0],0,example)
            assert (k!=(1<<(m-(1 if l in (0,a) else 2)))-1)==flag
            wrong+=flag
        print("Two-equation superposition, R, squared state error",R,2*F(wrong,1<<m))
    print("Mean squared state error over all",size,"images",2*mismatch,flush=True)


if __name__=="__main__":
    universal()
    caller()
    angle()
