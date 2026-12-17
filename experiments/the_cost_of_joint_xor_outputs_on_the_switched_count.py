"""A full-information cut check after a bounded nonlinear computation.

The exact diagonal optimum includes arbitrary linear sharing across all mask
bits after seeing the public measurement. Integer objective in units of 1/512.
Run with --full to verify the literal pairs as well.
"""
from collections import Counter
from dataclasses import dataclass
from itertools import combinations
from random import Random
from sys import argv
from unittest.mock import patch

import numpy as np

from charging_an_affine_bucket_on_the_genuine_signed_pair import H, X, high, chord
from measuring_the_first_projection_that_reads_a_switched_word import (
    Old, bit, dot, parity, physical, relabel, rename, satisfied,
)

P = 6
COUNT = 1 << P
CHANGES = [chord(high(H,x)) for x in X]
DECODE = {sum(parity(a&d)<<i for i,d in enumerate(CHANGES)):a for a in range(256)}
RELATION = 110
FREE = [i for i in range(8) if (RELATION>>i)&1==0]
TIED = [i for i in range(8) if (RELATION>>i)&1]
assert len(DECODE)==128 and all(not parity(r&RELATION) for r in DECODE)

# All product terms are supplied in the reduced instance instead of the
# shorter high-moment encoding used for growing parameters.
class Complete(Old):
    def __init__(self,setting):
        super().__init__(2,6,P,setting)
        table = {1<<i:w for i,w in enumerate(self.switched)}
        for i,j,w in self.final:
            table[(1<<i)|(1<<j)] = w
        for a in range(1,COUNT):
            if a not in table:
                one=a&-a
                table[a]=self.gate("and",table[one],table[a^one])
        self.table = table


def rank(vectors):
    basis = {}
    for value in vectors:
        while value:
            top = value.bit_length()
            if top not in basis:
                basis[top] = value
                break
            value ^= basis[top]
    return len(basis)


def setup(seed):
    rng = Random(seed)
    ref=Complete(0)
    raw=[rng.getrandbits(25) for i in range(ref.n+1)]
    cols=list(map(physical.fold,raw))
    all_words=[]
    for theta in range(COUNT):
        p=Complete(theta)
        w=p.inverse(0)
        assert all(bit(w,x)==int(a&theta==a) for a,x in p.table.items())
        all_words.append(2*w+1)
    assert rank(all_words)==COUNT
    labels = [dot(cols,x) for x in all_words]
    return raw,labels


def forms(pair):
    out=np.array([[parity(a&x)^(a>>P) for x in range(COUNT)]
                  for a in range(2*COUNT)],dtype=np.int16)
    if not pair:
        return out
    u,v=pair
    return np.vstack((out,out^(out[u]&out[v])))


@dataclass
class Optimum:
    value: int
    pair: tuple
    terms: list

    def masks(self):
        f=forms(self.pair)
        # Recover a common linear choice of diagonal readings. The masks
        # in DECODE differ by all eight bits. Force a fixed representative
        # by clearing its last bit at every evaluation.
        def lift(y):
            out=DECODE[y]
            return out ^ (255 if out&128 else 0)
        width=8 if self.pair else 7
        gate_masks=[lift(sum(((a>>i)&1)<<j for j,a in enumerate(self.terms)))
                    for i in range(width)]
        masks=[]
        for x in range(COUNT):
            old=x|COUNT
            if self.pair:
                u,v=self.pair
                old |= (parity(u&x) & parity(v&x))<<(P+1)
            mask=dot(gate_masks,old)
            assert all(parity(mask&d)==f[a,x] for d,a in zip(CHANGES,self.terms))
            masks.append(mask)
        return masks


def score(labels, masks, subset):
    win=sum(parity(masks[x]&CHANGES[labels[x]&7]) for x in subset)
    fresh=sum(parity(masks[x]&d) for x in subset for d in CHANGES)
    return win,fresh,8*win-fresh


def optimum(labels, subset, pair=()):
    f = forms(pair)
    n=len(f)
    coeff=np.zeros((8,COUNT),dtype=np.int16)
    for x in subset:
        coeff[:,x]=-1
        coeff[labels[x]&7,x]+=8
    value=coeff@f.T
    answer=[None]*8
    for i in FREE:
        answer[i]=int(np.argmax(value[i]))

    # The only relation on the eight root changes is RELATION. After
    # solving the tied forms, one linear right inverse restores all outputs.
    xx=np.arange(n)
    target=xx[:,None]^xx
    prev=value[TIED[0]]
    choices=[]
    for i in TIED[1:]:
        cand=prev[target]+value[i][None,:]
        who=np.argmax(cand,axis=1)
        prev=cand[xx,who]
        choices.append(who)
    state=0
    for i,who in reversed(list(zip(TIED[1:],choices))):
        answer[i]=int(who[state])
        state ^= answer[i]
    answer[TIED[0]]=state
    best=int(prev[0]+sum(int(value[i,answer[i]]) for i in FREE))
    return Optimum(best,pair,answer)


def compare(labels):
    cube=range(COUNT)
    constant=max(score(labels,[m]*COUNT,cube)[2] for m in range(256))
    zero=optimum(labels,cube)
    # Translations of either input to the AND add only an affine term.
    spaces={tuple(sorted((u,v,u^v))) for u,v in combinations(range(1,COUNT),2)}
    assert len(spaces)==651
    one=max((optimum(labels,cube,(u,v)) for u,v,w in sorted(spaces)),
            key=lambda a:a.value)
    # One adaptive parity followed by a different linear output in each child.
    proposals=[]
    for v in range(1,COUNT):
        pairs=[optimum(labels,[x for x in cube if parity(x&v)==b]) for b in range(2)]
        proposals.append((sum(a.value for a in pairs),v,pairs))
    gain,query,policies=max(proposals,key=lambda x:x[0])
    two=[p.masks() for p in policies]
    split=[two[parity(x&query)][x] for x in cube]
    assert score(labels,split,cube)[2]==gain
    print("seeded histogram of roots",sorted(Counter(a&7 for a in labels).items()))
    print("best constant gain units",constant)
    for opt in (zero,one):
        checked=score(labels,opt.masks(),cube)
        assert checked[2]==opt.value
        print("nonlinear input pair, win, fresh, gain units",opt.pair,*checked)
    print("one split and linear policies",query,*score(labels,split,cube))
    assert constant <= zero.value <= one.value <= gain
    return zero.masks(),one.masks(),split

def exercise_encoding():
    rng=Random(807)
    rows=[]
    for _ in range(12):
        order=list(range(P))
        rng.shuffle(order)
        prefix=0
        for i in order:
            prefix ^= 1<<i
            rows.append(prefix)
    encoded=[sum(parity(mask&x)<<i for i,mask in enumerate(rows)) for x in range(COUNT)]
    weight=min(x.bit_count() for x in encoded[1:])
    assert weight

    def mul(x,y):
        value=0
        while y:
            if y&1:
                value ^= x
            x <<= 1
            if x&128:
                x ^= 131
            y >>= 1
        return value

    # The successive nonzero powers exhaust the small check field.
    x=1
    seen=set()
    for _ in range(127):
        seen.add(x)
        x=mul(x,2)
    assert len(seen)==127 and x==1
    products=[1]*COUNT
    for j in range(128):
        # Products are functions of the sampled code bits. In the actual
        # circuit a multiplication by a known constant is a linear map.
        pick=[rng.randrange(len(rows)) for _ in range(28)]
        constants=[rng.randrange(128) for _ in pick]
        test=rng.randrange(128)
        for x,word in enumerate(encoded):
            value=1
            for index,c in zip(pick,constants):
                if word>>index&1:
                    value=mul(value,c)
            products[x] |= parity(value&test)<<(j+1)
    assert rank([2*w+1 for w in encoded])==7 and rank(products)==COUNT
    print("prefix rows, minimum distance, affine rank, product rank",
          len(rows),weight,7,rank(products))


def compressed(raw,labels):
    ref=Complete(0)
    cols=[physical.fold(c) for c in raw]
    # The inactive contributions agree. On the active part the signs
    # change the address only by the difference of true measurements.
    assert rank(ref.top(cols))==5
    keep=ref.omitting([0,1,2,3])
    keep ^= keep & -keep
    responses=Counter()
    y=ref.all^keep
    while True:
        w=ref.inverse(y)
        responses[dot(cols,2*w+1)]+=1
        if not y:
            break
        y=(y-1)&~keep
    assert keep.bit_count()==9 and sum(responses.values())==512
    assert all((responses[z]^responses[z^u^labels[0]])%2==0
               for z in range(32) for u in labels)
    print("active words at rank nine, address bins, parities",
          sum(responses.values()),len(responses),sum(w%2 for w in responses.values()))


def interface(labels):
    valuations=[]
    for v in range(1,32):
        chars = [1-2*parity(z&v) for z in labels]
        pair=[]
        for skew in (False,True):
            # Four independent bit rows, or a common bit masking all four.
            T=[((x>>1)&15) if x&1 or not skew else 0 for x in range(COUNT)]
            counts=Counter(T)
            corr=Counter()
            for i,x in enumerate(T):
                corr[x]+=chars[i]
            mass=sum(abs(corr[i]) for i in counts)
            pairs=sum(corr[i]**2 for i in counts)
            collisions=sum(c**2 for c in counts.values())
            derivative=sum(chars[x]*chars[x^b] for x in range(COUNT)
                           for b in range(COUNT) if T[x]==T[x^b])
            assert pairs==derivative and mass**2<=16*pairs
            pair.append((mass,pairs,collisions))
        valuations.append((v,pair))
    failures=[(v,data) for v,data in valuations if
              data[1][0]**2 * data[1][2] > data[1][1] * COUNT**2]
    assert failures
    print("failure of unit normalization, example",len(failures),*failures[0])


def branch_shift():
    # Check affine leaves preserving both points for a deliberately
    # dependent six-input circuit. Gate args use x,1,w1,w2,w3 in order.
    gates = [(5,18),(133,12),(263,165),(540,451)]
    def run(x):
        w=x|64
        for i,(a,b) in enumerate(gates):
            w |= (parity(a&w) & parity(b&w)) << (7+i)
        return w
    table=[run(x) for x in range(COUNT)]
    cells=0
    for h in range(1,COUNT):
        parts=[list(range(COUNT))]
        for a,b in gates:
            cut=[]
            for cell in parts:
                dif=table[cell[0]]^table[cell[0]^h]
                row= a if not parity(a&dif) else b if not parity(b&dif) else a^b
                # One invariant bit per gate. Ignore empty children.
                for s in range(2):
                    subset=[x for x in cell if parity(row&table[x])==s]
                    if subset:
                        cut.append(subset)
            parts=cut
        for part in parts:
            assert len(part)>=4 and all(x^h in part for x in part)
            assert rank([table[x] for x in part])==len(part).bit_length()
            assert len({table[x]^table[x^h] for x in part})==1
            cells+=1
    print("invariant affine leaves on 63 directions",cells)


def physical_pair(raw,labels,outputs):
    from array import array
    # Pick two settings differing in one literal where the chosen mask
    # responds to the new information in the exercise.
    old,new,_=outputs
    pairs=[(x,x^(1<<i)) for x in range(COUNT) for i in range(P)
           if parity((old[x]^new[x])&CHANGES[labels[x]&7]) and
           parity(new[x]&CHANGES[labels[x]&7]) and
           not parity(new[x^(1<<i)]&CHANGES[labels[x^(1<<i)]&7])]
    assert pairs
    pad=4096
    for trial,setting in enumerate(pairs[0]):
        p=Complete(setting)
        w=p.inverse(0)
        val=[0]+[3*bit(w,i) for i in range(1,p.n+1)]
        def encode(seed,paired):
            return (),raw,val,[0]*len(val),p.rows
        with patch.object(physical,"encoding",encode),patch.object(physical,"PAIRS",()), \
             patch.object(physical,"PAD",pad):
            _,_,data,_=physical.make(1878,False)
        late=physical.late
        with patch.object(late,"PAD",pad):
            f,start=late.circuit(400,source=lambda:data)
        n,C=f.full()
        names,rows=rename(n,C,Random(1878))
        first,second=(relabel(x,names) for x in f.pair(start))
        assert first!=second and satisfied(rows,first,second)
        address=data[2]
        assert address==labels[setting]
        changed=[late.chord(f.direct(f.raw(late.X[i%8] | ((i>>3)<<6)),positions=True))
                 for i in range(32)]
        assert changed==CHANGES*4
        reports=[]
        for values in outputs:
            mask=values[setting]
            actual=sum(1<<(abs(names[f.tags[i,i]])-1) for i in range(8)
                       if mask>>i&1)
            bit_value=parity(actual & (first^second))
            assert bit_value==parity(mask&changed[address])
            reports.append((mask,bit_value,sum(parity(mask&d) for d in changed)))
        print("names, clauses, setting, address, reports",n,len(rows),setting,address,reports)
        stream=array("i",(x for row in rows for x in row))
        if not trial:
            earlier=stream
        else:
            assert len(earlier)==len(stream)
            changes=[(i,x,y) for i,(x,y) in enumerate(zip(earlier,stream)) if x!=y]
            assert len(changes)==1 and changes[0][1]==-changes[0][2]
            print("signed literal",changes[0])
        del C,names,rows,f,stream


if __name__=="__main__":
    branch_shift()
    raw,labels=setup(1928)
    exercise_encoding()
    compressed(raw,labels)
    interface(labels)
    reports=compare(labels)
    if "--full" in argv:
        physical_pair(raw,labels,reports)
