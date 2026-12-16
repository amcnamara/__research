"""Fully substitute one hidden address row, grouping by the observed cut.

The decoder tries every needed guess. Only the scoring assertions use
the original payload. Tiny interpolated tables make the two signs and a
collision exact and do not test asymptotic concentration.
"""
from collections import Counter,defaultdict
from random import Random

from a_common_parity_for_public_clause_resets import Indexed
from adding_a_local_correction_to_a_public_parity import Cut
from adding_binary_indicators_before_choosing_the_public_bit import rename,relabel,shorten
from hidden_symmetric_words_on_a_public_noise_table import Pair
from one_activation_body_for_all_hashes_and_parity_masks import Alphabet,parity
from reading_a_parity_without_an_anchored_public_word import chart,bit
from recovering_a_witness_from_an_unsigned_public_duration import ok


def tiny(n,H):
    """A public receiver for the three-bit source. It can use either
    sign of a fixed prefix to gate an adaptively selected diagonal.
    """
    binary,tri=shorten(H)
    idx=Indexed(binary|tri)
    counts=Counter(tuple(sorted(map(abs,c))) for c in H)
    block,=[g for g,k in counts.items() if k==7]
    sols=[]
    for i in range(8):
        values=idx.closure({t if i>>j&1 else -t for j,t in enumerate(block)})
        if values is not None:
            sols.append(values)
    fixed,=sols
    assert 1 in fixed or -1 in fixed
    m,E=chart(n,H)
    live=[E[i,i] for i in range(m) if {E[i,i],-E[i,i]}.isdisjoint(fixed)]
    if not live:
        return Cut(0,(),0)
    return Cut(0,(min(live)-1,0),8 if 1 in fixed else 2)


def source(w):
    return [tuple(-i if z>>(i-1)&1 else i for i in range(1,4))
            for z in range(8) if z!=w]


def interpolate(F,values):
    # Lagrange at all field points via 1+(X+a)^(q-1).
    T=[]
    for i in range(F.q):
        c=0
        for a,v in enumerate(values):
            if a or i==F.q-1:
                c^=F.mul(v,F.power(a,F.q-1-i))
            if not i:
                c^=v
        T.append(c)
    return T


def tables(F):
    p=[]
    # Every nonzero difference of the diagonal occurs once. Arrange
    # the first two addresses of the live control to change disjoint cells.
    diff=[0,1,2,4,3,5,6,7]
    for i in range(3):
        vals=[]
        for d in diff:
            v=1 if d!=1 else 2
            vals.append((v>>i&1)+6*(d>>i&1))
        p.append(interpolate(F,vals))
    return p


def hardcoded(winner,R):
    f=Alphabet(3)
    return Pair(3,winner,3,1,2,2,R,tables(f),f)


def items(F,cols,H,rng,forced,flip):
    # Put just one earlier prefix at address one. Choose its complemented
    # orientation. Renumber every clause including both trial marks.
    old=abs(cols[forced])
    mapping=[None]+[1 if i==old else old if i==1 else i for i in range(1,F.last+1)]
    if (cols[forced]<0)!=flip:
        mapping[old]=-1

    def relabel_literal(t):
        return mapping[abs(t)]*(1 if t>0 else -1)

    perms=[None]+[relabel_literal(t) for t in cols[1:]]
    rows=[tuple(relabel_literal(t) for t in c) for c in H]
    rng.shuffle(rows)
    return perms,rows


def run(clauses,state,live,flip):
    rng=Random(state)
    # Frozen early prefix row zero and the reprogrammed row one.
    # Each address bit is the XOR of three rows. Arrange the other
    # two bits to be 00 or 01 and keep a genuine unknown first bit.
    offsets=[rng.randrange(16) for _ in range(3)]
    W=[offsets[0],0,0,offsets[1],offsets[1],int(live),offsets[2],offsets[2],0]
    sample=hardcoded(clauses,W)
    fixed=sample.out[0]-1
    assert sample.early[fixed]==0
    directions=Counter()
    results=[]
    # Guess the other address contributions and one real early bit.
    # Each word in a dummy pair has the same value at that early bit.
    dummy=[]
    for a in range(8):
        raw=sum(((a>>i)&1)<<(3*i) for i in range(3))
        dummy.append(sample.pair(0,raw))
        assert (sample.direct(raw)[0]!=sample.direct(raw)[1])==bool(a)
    restored=0
    by_address=defaultdict(lambda:[[0]*16 for _ in range(16)])
    audits=[]
    for u in range(16):
        W[1]=u
        F=hardcoded(clauses,W.copy())
        # Deterministic arrangement, no private values passed to tiny().
        cols,H=rename(*F.full(),Random(state+971))
        cols,H=items(F,cols,H,rng,fixed,flip)
        cut=tiny(F.last,H)
        assert cut.nonlinear==() or (cut.nonlinear[1]==0 and
                                     cut.nonlinear[0]+1 in {abs(cols[t]) for t in F.tags.values()})
        synthetic=[]
        if cut.nonlinear:
            label=cut.nonlinear[0]
            for a,(x,y) in enumerate(dummy):
                A,B=(relabel(z,cols)&~1 for z in (x,y))
                for g in range(2):
                    synthetic.append(cut(A|g)^cut(B|g))
            for b in range(8):
                for g in range(2):
                    by_address[label][2*b+g][u]=synthetic[2*b+g]-synthetic[2*(b^1)+g]
            directions[label]+=1
        audits.append((u,F,cols,H,cut,synthetic))
    # Direct Walsh list at the pilot width. Index zeroth bit is the
    # constant coordinate. No signs, addresses or guesses retained as advice.
    verified=set()
    peaks=[]
    for trials in by_address.values():
        scores=[]
        for tab in trials:
            for a in range(8):
                corr=sum(v*(1-2*parity(i&(2*a+1))) for i,v in enumerate(tab))
                if abs(corr)>=8:
                    scores.append(abs(corr))
                    if ok(clauses,a):
                        verified.add(a)
        peaks.append(max(scores))
    # Independent scoring only after decoding.
    gold,=[x for x in range(8) if ok(clauses,x)]
    assert verified=={gold} and set(peaks)=={8}
    assert sorted(directions.values())==([8,8] if live else [8])
    for u,F,cols,H,cut,S in audits:
        A,B=(relabel(t,cols) for t in F.pair(gold))
        assert ok(H,A) and ok(H,B)
        got=cut(A)^cut(B)
        assert got==(A!=B)
        if S:
            expected=parity((offsets[0]^u)&(gold*2+1))+2*int(live)
            g=A&1
            assert S[2*expected+g]==got and sum(S[g::2])==4 and sum(S[1-g::2])==0
        results.append(got)
        restored+=len(H)
    return sum(results),len(by_address),restored,(sample.last,len(sample.rows))


if __name__=="__main__":
    hist=Counter()
    checks=0
    for w in range(8):
        for live in (False,True):
            for flip in (False,True):
                good,slots,total,size=run(source(w),1901+w,live,flip)
                hist[good,slots]+=1
                checks+=2*total
    print(size,sorted(hist.items()),checks,"clause checks")
