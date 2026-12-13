"""Check full pins, a false fixed diagonal and the guarded SAT label order.

The compact instance materializes every corrected entry. The guarded test
instantiates a smaller pigeon guard and checks expanded literal offsets and
joint evaluation ranks. It does not try to write a full order-twenty table.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from random import Random

from check_near_uniform_protected_syndromes_by_affine_sampling import injection_tensor
from near_uniform_protected_syndromes_by_affine_sampling import Field, parameters
from normalized_cubic_slices_on_a_signed_three_sat_input import holds
from pinning_public_field_lists_through_all_selector_slots import basis, evaluate, locations
from rechecking_the_cubic_encoder_after_a_tentative_sat_pin import Pigeons, injection_margins


def small_columns():
    # Two proper positive clauses on disjoint triples. The two clause
    # labels determine all six variable bits, including in contractions.
    E=Field(65536)
    def choices(k):
        return [sum(1 << (6*k+2*i+b) for i,b in enumerate(t)) | (1 << (11+7*k+j))
                for j,t in enumerate(product((0,1),repeat=3)) if j]
    rows=[choices(0),choices(1)]
    hist=Counter()
    for z in range(E.q):
        powers=tuple(E.powers(z,26))
        a,b=([evaluate(powers,v) for v in row] for row in rows)
        dirs=basis([x^a[0] for x in a[1:]]+[y^b[0] for y in b[1:]])
        hist[1<<len(dirs),len({x^y for x in a for y in b})]+=1
    scores=[sum(F(n,p[i]) for p,n in hist.items()) for i in (0,1)]
    assert scores[0]<25<scores[1]
    print("proper clauses Q=65536",hist,"scores",*scores)


def inverse(columns):
    D={}
    for i,x in enumerate(columns):
        mask=1<<i
        while x and x.bit_length() in D:
            pivot,v=D[x.bit_length()]
            x^=pivot
            mask^=v
        if x:
            D[x.bit_length()]=x,mask

    def apply(x):
        mask=0
        while x:
            pivot,v=D[x.bit_length()]
            x^=pivot
            mask^=v
        return mask
    return len(D),apply


def joint(E,points,length):
    return tuple(sum(a << (j*E.width) for j,a in enumerate(vals))
                 for vals in zip(*(E.powers(z,length) for z in points),strict=True))


def dot(x,y):
    return (x&y).bit_count()&1


def compact():
    n,real,fake=injection_tensor(2,0)
    assert n==18
    start=sum(1<<i for i,j in real if i==j)
    initial=sum(1<<i for i,j in fake if i==j)
    base=[sum(1<<j for j in range(n) if tuple(sorted((i,j))) in fake) for i in range(n)]
    assert start&3==1 and initial&3==2

    def trial(E,points,r):
        # Add r Boolean label pairs. A one in any pair conflicts with
        # the genuine first label. The genuine word is thus still unique.
        p=joint(E,points,n+2*r)
        flips=[p[i]^p[i+1] for i in range(n,len(p),2)]
        rank,S=inverse(flips)
        baseline=sum(1<<(n+2*i) for i in range(r))
        constant=evaluate(p,baseline)
        def pin(s):
            bits=baseline^sum(3<<(n+2*i) for i in locations(s))
            v=initial^bits
            y=evaluate(p,v)
            # Pull back the appended x=1 masks. The old active row at the
            # baseline is s_i * total, plus S(M - y * total) on the baseline.
            adjust=evaluate(p,bits)^y
            rows=[1<<i for i in range(n)]
            correction=[S(a^(adjust if j<2 else 0)) for j,a in enumerate(p[:n])]
            for i in range(r):
                g=(3 if (s>>i)&1 else 0)^sum(((x>>i)&1)<<j
                                            for j,x in enumerate(correction))
                rows.extend((3^g,g))
            diag=0
            for j,g in enumerate(rows):
                col=evaluate(base,g)
                support=sum(dot(a,col)<<i for i,a in enumerate(rows))
                diag|=((support>>j)&1)<<j
                total=dot(3,col)
                assert evaluate(p,support)==(y if total else 0)
                assert all(dot(3<<k,support)==total for k in range(n,len(rows),2))
                if j>=n:
                    assert not support>>(j^1)&1
                    if j%2:
                        assert not support&1
            assert diag==v
            return y
        def by_value(y):
            s=S(y^constant^evaluate(p,initial))
            assert pin(s)==y
        return rank,pin,by_value

    E=Field(4096)
    rank,_,by_value=trial(E,[2],12)
    assert rank==12
    for y in range(E.q):
        by_value(y)
    print("compact all y",E.q,"accepted at z=2, genuine",1)
    E=Field(16384)
    tests=[(2,3),(2,4),(2,3,4),(3,5,6),(6,7)]
    rng=Random(1983)
    patterns=[rng.getrandbits(28) for _ in range(32)]
    for points in tests:
        rank,pin,_=trial(E,points,28)
        assert rank in (14,28)
        if points==(2,4):
            assert rank==14
        if points==(2,3):
            assert rank==28
        for s in patterns:
            pin(s)
        print("compact same 32 diagonals",points,rank)


def guarded(forced,half):
    q=10  # d=2, up to four pigeons per pair of labels
    inner=Pigeons(forced,q,half,1)
    outer=Pigeons(forced,q,half,0)
    values=outer.genuine()
    assert outer.rows[7]==(1,2 if forced else -2,3)
    # Reuse outer wire 2 as the public marker. Force it ONLY inside
    # guarded source clauses with the prescribed two padding variables.
    del outer.rows[7],outer.where[7]
    pad=outer.new(None),outer.new(None)
    values.update({pad[0]:0,pad[1]:1})
    offset=outer.n
    for owner in inner.owner[1:]:
        outer.new(owner)
    values.update({offset+j:b for j,b in inner.genuine().items()})
    shift=lambda x:x+offset if x>0 else x-offset
    clauses=[tuple(map(shift,row)) for row in inner.rows]
    clauses.extend((2 if forced else -2,s*pad[0],t*pad[1])
                   for s,t in product((-1,1),repeat=2))
    where=len(outer.rows)
    for a,b,c in clauses:
        v=outer.new(None)
        values[v]=int(not holds((a,),values))
        outer.put(None,(1,a,v))
        outer.put(None,(-v,b,c))
    assert all(holds(row,values) for row in outer.rows)
    names=outer.labels()
    changes=[]
    for x,j in inner.segments[0]:
        x+=offset
        k=where+2*j+1
        v=-outer.rows[k][0]
        f=3+offset
        assert outer.rows[k]==(-v,f,-x)
        assert outer.rows[k-1]==(1,offset+1,v)
        assert values[x]==0 and values[v]==1
        i=2*(x-1)
        h=2*outer.n+7*k
        change=(i,i+1,h,h+2)
        for bit in (0,1):
            assert names[i+bit]=={x:bit}
            assert names[h+2*bit]=={f:0,x:bit,v:0}
        changes.append(change)
    u,_,w,_=changes[0]
    assert all((a,b,c,t)==(u+2*j,u+2*j+1,w+14*(j^int(j>=2*half)),
                            w+2+14*(j^int(j>=2*half)))
               for j,(a,b,c,t) in enumerate(changes))
    d,m,Q,_=parameters(len(names),F(1,100))
    assert (d,m)==(20,649)  # use the full-code field-size rule only
    E=Field(Q)
    assert 2*E.width<=half
    for points in ((2,3),(2,4),(2,3,4),(2,),(0,1),(6,7)):
        powers=joint(E,points,len(names))
        rank=len(basis(powers)) if points!=(0,1) else 0
        have=len(basis(powers[a]^powers[b]^powers[c]^powers[t] for a,b,c,t in changes))
        assert have==rank
        print("expanded sign,L,Q,points,rank",forced,len(names),Q,points,rank)
    counts={}
    for j in range(1,E.width+1):
        if E.width%j==0:
            counts[j]=2**j-sum(v for i,v in counts.items() if j%i==0)
    assert sum(counts.values())==Q
    limit=2+sum(F(n,2**j) for j,n in counts.items() if j>1)
    assert limit<=E.width+1<len(names)-E.width
    print("field degree census, score cap",counts,limit)


if __name__=="__main__":
    assert injection_margins(4)>0
    compact()
    for sign in (0,1):
        guarded(sign,64)
    small_columns()
