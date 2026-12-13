"""Full binary bucket eliminations and exact affine-law checks."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from random import Random

from check_odd_prefixes_before_generating_a_public_pair import physical
from check_protected_offsets_by_full_binary_prism_tensors import gate_space
from pinning_public_field_lists_through_all_selector_slots import FiberPins,evaluate
from whole_slot_affine_buckets_for_a_public_selector import public,restrict,read,fresh


def problem(n):
    # The four-pigeon model of 82979f67 with n Boolean blocks free only
    # in the impossible mode. Every genuine selector has mode zero.
    gs=[(0,1)]+[tuple(range(j*4+2,(j+1)*4+2)) for j in range(4)]
    gs+=[(18+2*i,19+2*i) for i in range(n)]
    def conflict(i,j):
        if j>=18:
            return i==0 and j%2==1
        a,b=(i-2)%4,(j-2)%4
        if i<2:
            return i!=int(b!=3)
        return (a==3)!=(b==3) or a==b!=3
    return FiberPins(gs,conflict,2)


def columns(R,e):
    return (0,e)+(0,)*16+tuple(x for a in R for x in (0,a))


def widths():
    P=problem(4)
    for h in range(1,6):
        H=1<<h
        total=H**4
        ranks=Counter()
        for C in product(range(H),repeat=4):
            s={0}
            for x in C:
                s|={v^x for v in s}
            ranks[len(s),1 in s]+=1
        d=sum(v for (x,_),v in ranks.items() if x<H)
        f=sum(v for (x,hit),v in ranks.items() if not hit)
        assert sum(F(v*16,x) for (x,_),v in ranks.items())/total==1+F(15,H)
        assert F(d,total)<=(H-1)*F(1,16)
        # Actual eliminations at each rank, with the mode output inside
        # or outside the image. An outside bit forces the unique selector.
        for r,inside in ranks:
            rank=r.bit_length()-1
            R=tuple(1<<j if j<rank else 0 for j in range(4))
            e=0 if inside else 1<<rank
            assert e<H
            b=restrict(P,columns(R,e),0)
            assert b.size>=1+16//r if inside else b.size==1
        print("width,maps,deficient,1 outside,fresh hit",h,total,d,f,F(d,total*H))


def small():
    P=problem(4)
    tally=Counter()
    fixed=0
    for C in product(range(4),repeat=4):
        s={0}
        for x in C:
            s|={v^x for v in s}
        e=next((x for x in range(4) if x not in s),1)
        M=columns(C,e)
        for t in range(4):
            b=restrict(P,M,t)
            if t==0:
                tally[len(s),b.size]+=1
                assert (b.size==1)==(len(s)<4)
            elif len(s)==4:
                assert b.size>=4
            ok=read(P,M,t,1)
            assert bool(ok)==(len(s)<4 and t==0)
        fixed+=bool(read(P,columns(C,1),0,1))
    assert tally=={(1,1):1,(2,1):45,(4,2048):210} and fixed==31
    print("2-bit exact diagonal sizes",tally,"fresh 46/1024, fixed 31/1024")


def balanced():
    # N=16, H=4. Exhaust the distribution on mode and four free bits.
    # Outputs on all 32 arguments are uniform; check every difference.
    P=problem(4)
    H=4
    alpha=F(3,16)
    delta=(F(1,H)-alpha/2)/(1-alpha)
    probs=[Counter() for _ in range(32)]
    collisions=Counter()
    success=joint=F(0)
    for R in product(range(H),repeat=4):
        image={evaluate(R,x) for x in range(16)}
        if len(image)==1:
            continue
        if len(image)==2:
            choices=[(0,b,alpha/45/4) for b in range(H) if b not in image]
            choices+=[(b,a,p) for a,b,p in choices]
        else:
            choices=[(a,b,(1-alpha)/210*(delta/3 if not a or not b else
                                           (1-2*delta)/6))
                     for a,b in product(range(H),repeat=2) if a!=b]
        for a,b,p in choices:
            M=columns(R,a^b)
            ans=read(P,M,a,1)
            assert bool(ans)==(len(image)==2 and a==0)
            success+=p*bool(ans)
            for x in range(32):
                y=evaluate(R,x&15)^(b if x>>4 else a)
                probs[x][y]+=p
                if x and y==a:
                    collisions[x]+=p
                if x==1 and y==a==0:
                    joint+=p
    assert all(list(row.values())==[F(1,4)]*4 for row in probs)
    assert all(collisions[x]==F(1,4) for x in range(1,16))
    assert max(collisions.values())==F(1,4)
    assert joint!=F(1,16) and success==F(3,32)
    print("weak uniform, joint zeros on 0/1, singleton hit",delta,joint,success)


def positives():
    both=set()
    for sign in (1,-1):
        clauses=((sign,2,-3),)
        P=FiberPins(*gate_space(clauses),3)
        counts=Counter()
        words=set()
        # All 3x3 binary maps on the actual three variable indicators.
        for C in product(range(8),repeat=3):
            M=tuple(0 if i%2==0 or i>=6 else C[i//2] for i in range(13))
            for t in range(8):
                b=restrict(P,M,t)
                counts[0 if b is None else b.size]+=1
                if b is not None and b.size==1:
                    got=read(P,M,t,1)
                    assert len(got)==1
                    words.add(got[0])
        assert counts=={0:1645,1:1470,2:882,8:49,4:49,64:1} and len(words)==7
        # A second test hashes *all* variable and clause labels.
        for seed in range(20):
            w=public(clauses,3,fresh(13,3,16,Random(seed)),1)
            if w is not None:
                assert any(w[abs(x)]==(x>0) for x in clauses[0])
                both.add(w[1])
        print("one clause",sign,counts,"distinct singleton returns",len(words))
    no=tuple(tuple(i*s for i,s in enumerate(t,1)) for t in product((-1,1),repeat=3))
    assert public(no,2,fresh(62,3,16,Random(123)),1) is None
    assert both=={0,1}
    return tuple(sorted(both))


if __name__=="__main__":
    small()
    balanced()
    widths()
    physical(positives())
