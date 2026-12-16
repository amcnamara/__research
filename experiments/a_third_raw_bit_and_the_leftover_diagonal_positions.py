"""Raw corrected cuts before adding any new parity gate.

First test: canonical variable order for the two-share print. Second:
arbitrary renaming, complements, clause and literal order on the protected
walk. Every cut has a truth table on actual positions, valid even off the
two scored words. The only use of the words is in the independent checks.
"""
from collections import Counter,defaultdict
from fractions import Fraction as Q
from itertools import combinations,product
from random import Random

from adding_a_local_correction_to_a_public_parity import Cut
from adding_binary_indicators_before_choosing_the_public_bit import rename,relabel,shorten
from hiding_the_positions_of_an_even_walk_in_a_public_array import Walk
from hidden_symmetric_words_on_a_public_noise_table import Alphabet,parity,unique
from one_public_walk_for_all_constant_correction_sizes import get_protected,satisfied
from reading_a_parity_without_an_anchored_public_word import bit,chart


def earlier_layout():
    field=Alphabet(4)
    return Walk(8,(),8,[0]*12,[[0]*2 for _ in range(13)],field,[2]*16)


def first_cut(layout,rows):
    # The skeleton specifies only the arities and the canonical names.
    # Last factor of equality to zero is minus the high bit of the share.
    # Its signed positive reading is in the ternary AND clause.
    high=[]
    for wires in layout.prefixes[0]:
        t=wires[0]
        op,(a,b)=layout.ops[t]
        assert op=="and"
        loc={abs(a),abs(b),t}
        c,=[c for c in rows if set(map(abs,c))==loc]
        z,=[v for v in c if abs(v)==abs(b)]
        high.append(z)
    phases=int((high[0]<0)^(high[1]<0))
    truth=sum(1<<u for u in range(4,8) if parity(u&3)==phases)
    return Cut(sum(bit(layout.tags[i,i]) for i in range(4)),
               tuple(abs(v)-1 for v in high)+(layout.tags[3,3]-1,),truth)


def earlier():
    rng=Random(346761)
    skeleton=earlier_layout()
    tally=Counter()
    for i,j in product(range(8),repeat=2):
        # Set the vector to the last standard basis vector, which
        # cannot equal a nonzero weight-two difference.
        idx=[]
        for k in (i,j):
            s=rng.randrange(8)
            idx.extend([s,s^k])
        desired=[0]*7+[1,0]+idx
        p=[[x^(rng.getrandbits(1)<<3),rng.getrandbits(4)] for x in desired]
        F=Walk(8,unique(),8,[0]*12,p,Alphabet(4),[2]*16)
        n,H=F.full()
        assert n==skeleton.last
        H=[tuple(rng.sample(c,3)) for c in H]
        rng.shuffle(H)
        c=first_cut(skeleton,H)
        x,y=F.pair(85)
        assert satisfied(H,x,y)
        assert (x==y)==(i==j)
        s=3 if i<4 else 4
        assert c(x)^c(y)==int((i<s)^(j<s))
        assert len(c.nonlinear)==3
        tally[x==y,c(x)^c(y)]+=1
    assert tally=={(True,0):8,(False,0):22,(False,1):34}
    print("two-share",n,len(H),sorted(tally.items()),flush=True)


def observe(n,H):
    m,entry=chart(n,H)
    diag=tuple(entry[i,i] for i in range(m))
    scopes=defaultdict(list)
    alltags=set(entry.values())
    for c in shorten(H)[1]:
        scope=tuple(map(abs,c))
        if len(alltags.intersection(scope))==1:
            scopes[scope].append(c)
    signs={}
    for triple,rows in scopes.items():
        if len(rows)!=2:
            continue
        t,=alltags.intersection(triple)
        if t in diag:
            z,=set(rows[0]).intersection(rows[1])
            assert t not in signs
            signs[t]=z
    return diag,tuple(signs[v] for v in diag)


def factors(n):
    # A perfect matching in every round. Each pair occurs exactly once.
    assert n%2==0
    q=n-1
    for a in range(q):
        yield ([(q,a)]+[((a-i)%q,(a+i)%q) for i in range(1,n//2)])


def residual(m,h):
    u=m-2*(h-1)
    for U in combinations(range(m),u):
        live=[v for v in range(m) if v not in U]
        for pairs in factors(len(live)):
            for flips in product((0,1),repeat=len(pairs)):
                R=tuple(live[p[z]] for p,z in zip(pairs,flips))
                for i in live:
                    yield U,R,i


def together(index,ri,resbits):
    diag,gates=index
    U,R,i=ri
    out=sum(bit(diag[v]) for v in R)^bit(diag[i])
    D=gates[i]
    out^=sum(bit(diag[j]) for k,j in enumerate(U) if resbits>>k&1)
    terms=(abs(D)-1,)+tuple(diag[j]-1 for j in R)
    tab=sum(1<<t for t in range(1<<len(terms)) if (t&1)^(D<0) and parity(t>>1))
    return Cut(out,terms,tab)


def direct(index,i):
    return Cut(bit(index[0][i]),(),0)


def terms(triple,resbits):
    U,R,i=triple
    x=sum(1<<j for k,j in enumerate(U) if resbits>>k&1)
    return x,sum(1<<j for j in R),i


def expected(d,event):
    x,y,i=event
    return parity(d&x)^(1 if d>>i&1 else parity(d&y))


def second_cut(n,index,menu,bits):
    if bits(4)==0:
        return direct(index,bits(3))
    j=bits((len(menu)-1).bit_length())
    if j>=len(menu):
        return Cut(bits(n),(),0)
    return together(index,menu[j],bits(2))


def second():
    rng=Random(13258)
    F=get_protected()
    n,H=F.full()
    X,Y=F.pair(85)
    cols,H=rename(n,H,rng)
    x,y=relabel(X,cols),relabel(Y,cols)
    assert satisfied(H,x,y)
    index=observe(n,H)
    diag,gates=index
    assert set(diag)=={abs(cols[F.tags[i,i]]) for i in range(8)}
    assert all(gates[diag.index(abs(cols[F.tags[i,i]]))]==cols[F.delta[i,i]]
               for i in range(8))
    d=sum(1<<i for i,t in enumerate(diag) if (x^y)&bit(t))
    menu=list(residual(8,4))
    assert len(menu)==6720
    sz=1<<(len(menu)-1).bit_length()
    events=Counter()
    for trial in menu:
        for b in range(4):
            c=together(index,trial,b)
            event=terms(trial,b)
            assert len(c.nonlinear)==4 and (c(x)^c(y))==expected(d,event)
            events[event]+=1
    for i in range(8):
        c=direct(index,i)
        assert c(x)^c(y)==(d>>i&1)
    for _ in range(512):
        assert len(second_cut(n,index,menu,rng.getrandbits).nonlinear) in (0,4)
    minimum=Q(1)
    rows=defaultdict(list)
    for D in range(1,256):
        selected=sum(a*(2*expected(D,e)-1) for e,a in events.items())
        saved=Q(selected,2*sz*4)
        if D.bit_count()>6:
            assert saved==0
        gain=Q(15,16)*saved+Q(D.bit_count()-4,128)
        assert gain>0
        minimum=min(minimum,gain)
        rows[D.bit_count()].append(gain)
    print("residual",n,len(H),d,len(menu),sz,minimum,
          [(s,min(v),max(v)) for s,v in rows.items()],flush=True)


if __name__=="__main__":
    earlier()
    second()
