"""Exact corner bounds, independent selectors and public prime-row checks."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from random import Random

from coded_affine_filters_on_whole_hybrid_graphs import rank
from naming_a_multiparty_dnf_term_in_public_clause_activations import public_rows, verify
from one_activation_body_for_all_hashes_and_parity_masks import Alphabet, HashBody, parity
from two_labels_per_axis_for_hidden_affine_choices import (
    forms, hashed, pair_test, small_flat, threshold,
)


def fee(m,p):
    return 2*((1-p/2)**m-(1-p)**m)


def regional():
    rng=Random(84)
    tests=0
    for r,D in ((1,3),(2,2),(3,2),(2,3)):
        n=r*D
        H=forms(r,D)
        q=5
        table={(a,b):rng.getrandbits(q) for a in H for b in range(2)}
        queries=list(combinations(range(1<<D),2))
        for choices in product(queries,repeat=r):
            fix=pair_test(choices,D)
            assert len(fix)==rank(a for a,_ in fix)==r*(D-1)
            forbidden={(a,b^1) for a,b in fix}
            known={slot:x for slot,x in table.items() if slot not in forbidden}
            assert len(known)==2*len(H)-len(fix)
            actual=[u for u in range(1<<n) if all(parity(u&a)==b for a,b in fix)]
            wanted={sum(v<<(i*D) for i,v in enumerate(sel))
                    for sel in product(*choices)}
            assert set(actual)==wanted
            G=[u+sum(known[a,parity(a&u)]<<(n+i*q) for i,a in enumerate(H))
               for u in actual]
            assert rank(2*x+1 for x in G)==r+1
            tests+=1
    count=0
    for m in (1,2,4):
        for R in combinations(range(16),m):
            if m==4 and R[0]^R[1]^R[2]^R[3]:
                continue
            fix=small_flat(4,R)
            assert R==tuple(u for u in range(16) if all(parity(u&a)==b for a,b in fix))
            count+=1
    print("products and small flats",tests,count)


def box():
    # g is the indicator of the omitted set. For each corner pattern,
    # test that its average to power four is at most the all-g average
    # to power the number of g positions.
    N=4
    U=N**4
    observed=0
    best=0
    for rows in product(range(1<<N),repeat=N):
        cols=[sum((a>>j&1) for a in rows) for j in range(N)]
        count=[a.bit_count() for a in rows]
        M=sum(count)
        # Mixed Cauchy terms by subset size, up to symmetry.
        corners=[M*N**2,N*sum(x*x for x in count),N*sum(x*x for x in cols),
                 M*M,sum(count[i]*cols[j] for i in range(N) for j in range(N)
                         if rows[i]>>j&1)]
        full=sum((a&b).bit_count()**2 for a in rows for b in rows)
        for value,k in zip(corners,[1,2,2,2,3],strict=True):
            assert value**4<=full**k*U**(4-k)
            observed+=1
        # Count every box with its independent-corner score. A repeated
        # coordinate is allowed and corners are labelled in this identity.
        c,a,b,d,h=corners
        score=U+4*c+2*a+2*b+2*d+4*h-15*full
        best=max(score,best)
        if M in (0,3,5,11) and rows==tuple(sorted(rows)):
            direct=0
            for i,j,t,v in product(range(4),repeat=4):
                good=sum(1-(rows[l]>>z&1) for l in (i,j) for z in (t,v))
                if good:
                    direct+=1<<(4-good)
            assert direct==score
    print("complete box tests",observed,"maximum surrogate",F(best,8*U))
    p=F(9,10)
    # A first-axis-only function repeated across the two other endpoints.
    actual=p*(1-p)+p*p/8
    assert actual>fee(4,p)
    print("axis control",actual,fee(4,p))


def planes():
    # Four ordered corners A,B,C,A+B+C, including degeneracies.
    N=16
    P=[sum(1<<u for u in R) for R in combinations(range(N),4)
       if not R[0]^R[1]^R[2]^R[3]]
    counts=[0]*(1<<N)
    for q in P:
        counts[q]=1
    for i in range(N):
        for u in range(1<<N):
            if u>>i&1:
                counts[u]+=counts[u^(1<<i)]
    total=0
    for g in range(1<<N):
        h=g.bit_count()
        q=24*counts[g]+3*h*h-2*h
        x=F(h,N)
        p=1-x
        g4=F(q,N**3)
        for m in (1,2,4):
            prod=x**m if m<4 else g4
            e=2*(((1+x)/2)**m+(prod-x**m)/2**m-prod)
            one=m*(x**(m-1)-prod)
            assert e<=fee(m,p) and one<=m*p*x**(m-1)
            total+=1
    print("one common density on 1,2,4",total)


def sampler():
    # Exhaust all cubic seeds on four designated elements of GF(16).
    field=Alphabet(4)
    words=[0,3,12,15]
    table=[]
    for word in words:
        powers=[1]
        for _ in range(3):
            powers.append(field.mul(powers[-1],word))
        table.append([[field.mul(s,p) for s in range(16)] for p in powers])
    vectors=[]
    cut=threshold(4,4)
    hits=[0]*16
    for a,b,c,d in product(range(16),repeat=4):
        outputs=tuple(t[0][a]^t[1][b]^t[2][c]^t[3][d] for t in table)
        vectors.append(outputs)
        hits[sum((z<cut)<<i for i,z in enumerate(outputs))]+=1
    assert len(set(vectors))==16**4
    assert all(h==cut**i.bit_count()*(16-cut)**(4-i.bit_count())
               for i,h in enumerate(hits))
    f=sum((h*F(2,1<<i.bit_count()) for i,h in enumerate(hits) if i),F(0))/16**4
    assert f==fee(4,F(cut,16))
    print("seeds, cutoff, force",len(vectors),cut,f)
    seed=Random(28)
    for r in (2,5,8):
        m=1<<r
        p=F(threshold(m,16),65536)
        assert 1<=2*m*p<=4
        keep=hashed(r,m,16,seed)
        print("hashed",m,float(p),sum(keep(x) for x in range(m)))


def source():
    # x1=x2 and x3=x4 in original positions.
    return [(a*(x+1),-a*(x+2),b*((x+2)%4+1))
            for x,a,b in product((0,2),(-1,1),(-1,1))]


def signed():
    # For this small chart tabulate a retention bit on every original word.
    # In all 16 cases choose omitted bits outside the affine graph too.
    # Name four conjunctions for the first and third variable.
    W=[0,3,12,15]
    seed=Random(7)
    assert rank(2*x+1 for x in W)==3
    assert rank(Alphabet(4).tag(x,8) for x in W)==4
    gates=[]
    for i in range(4):
        f=5+i
        b,c=(1 if i&1 else -1),(3 if i&2 else -3)
        gates.append((-b,-c,f))
        for lit in (b,c):
            gates.extend([(-f,lit,2),(-f,lit,-2)])
    kept=Counter()
    checked=0
    for mask in range(16):
        cut=seed.getrandbits(16)
        for j,x in enumerate(W):
            cut=(cut&~(1<<x))|((mask>>j&1)<<x)
        clauses=source()+gates
        for x in range(16):
            a=(x&1)+2*((x>>2)&1)
            if not cut>>x&1:
                clauses.append((-(5+a),2*(-1)**(x>>1&1),4*(-1)**(x>>3&1)))
        p=HashBody(8,clauses)
        words=[x for x in range(256) if p.verified(x)]
        assert words==sorted(x+(16<<j) for j,x in enumerate(W) if mask>>j&1)
        tags=[p.field.tag(x,p.t) for x in words]
        assert rank(tags)==len(words)==rank(2*x+1 for x in words)
        axes=[]
        vis=[]
        for j in range(p.D):
            col=sum((x>>j&1)<<l for l,x in enumerate(tags))
            if rank(vis+[col])>len(vis):
                axes.append(j)
                vis.append(col)
        tally=[0]*4
        base=public_rows(p,None,(0,)*p.prefix)[0][p.mark:]
        for z,bits in product((0,1),range(1<<len(axes))):
            h=sum((bits>>i&1)<<j for i,j in enumerate(axes))
            wanted=[parity(x&h)^z for x in tags]
            tally[sum(1<<v for v in set(wanted))]+=1
            if bits in {0,1,(1<<len(axes))-1}:
                history=p.history(0,4,[0]*(p.q-1),h,z)
                for x,answer in zip(words,wanted,strict=True):
                    for b in (0,1):
                        trial=tuple((j,v+1,v+1) for j,v in enumerate(history+(b,)))+base
                        assert verify(p,history,b,trial,p.complete(history,b,[x]))==(b==answer)
                        checked+=1
        m=len(words)
        assert tuple(tally)==((0,2,2,(2<<m)-4) if m else (2,0,0,0))
        kept[m,tuple(tally)]+=1
    print("full active",p.n,len(p.base),p.t,"extension words",words,sorted(kept.items()),checked)


if __name__=="__main__":
    regional()
    box()
    planes()
    sampler()
    signed()
