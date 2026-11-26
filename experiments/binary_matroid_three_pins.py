"""Check three named binary cycle/cocycle states against recoded circuit tests."""

from itertools import combinations, permutations, product
from random import Random

from css_regular_recognition import recover, local_complement


def bits(mask):
    while mask:
        b=mask&-mask
        yield b.bit_length()-1
        mask^=b


def linear(cols,w):
    a=0
    for i in bits(w):
        a^=cols[i]
    return a


def span(cols):
    result={0}
    for c in cols:
        result.update([x^c for x in result])
    return result


def rank(cols):
    return len(span(cols)).bit_length()-1


def known_words(cols):
    n=len(cols)
    p=max(cols,default=0).bit_length()
    cycles=[w for w in range(1<<n) if not linear(cols,w)]
    cuts={sum(((h&a).bit_count()%2)<<i for i,a in enumerate(cols)) for h in range(1<<p)}
    return cycles,cuts


def direct_pairs(cols):
    cycles,cuts=known_words(cols)
    return {(c&7,d&7) for c in cycles for d in cuts if not c&d}


def dual_cols(cols):
    cyc,_=known_words(cols)
    base=[]
    for w in cyc:
        if w not in span(base):base.append(w)
    return [sum(((w>>i)&1)<<j for j,w in enumerate(base)) for i in range(len(cols))]


def triple_circuit(cols):
    # Tiny independent oracle: a circuit is an inclusion-minimal nonempty dependency.
    cycs,_=known_words(cols)
    for w in cycs:
        if w&7==7 and not any(v and v!=w and v&w==v for v in cycs):
            return True
    return False


GL=[w for w in permutations(range(1,8),3) if rank(w)==3]


def transform(s,t,kind):
    if kind=='line':
        return next(w for w in GL if linear(w,7)==s)
    return next(w for w in GL if all((t&c).bit_count()&1 for c in w))


def recode(cols,s,t,kind):
    w=transform(s,t,kind)
    return [linear(cols[:3],z) for z in w] + cols[3:]


def oracle(cols,s,t,kind):
    mat=recode(cols,s,t,kind)
    return triple_circuit(mat if kind=='line' else dual_cols(mat))


def contraction(cols,i):
    p=cols[i].bit_length()-1
    return [x ^ cols[i] if p>=0 and x>>p&1 else x for j,x in enumerate(cols) if i!=j]


def find_pair(cols,s,t):
    cycles,cuts=known_words(cols)
    if not s or not t:
        c=next((x for x in cycles if x&7==s),None)
        d=next((x for x in cuts if x&7==t),None)
        return (c,d) if c is not None and d is not None else None
    for kind in ('line','plane'):
        if not oracle(cols,s,t,kind):continue
        a=cols[:]
        contracted=0
        while len(a)>3:
            i=len(a)-1
            if oracle(a[:-1],s,t,kind):a.pop()
            else:
                a=contraction(a,i)
                assert oracle(a,s,t,kind)
                contracted|=1<<i
        c=next(x for x in cycles if x&7==s and not x&~(contracted|7))
        d=next(x for x in cuts if x&7==t and not x&contracted)
        assert not c&d
        return c,d
    return None


def state_tests():
    rng=Random(85422)
    instances=targets=affirmative=0
    for n in range(3,9):
        for _ in range(12):
            k=rng.randrange(1,min(n,5)+1)
            cols=[rng.randrange(1<<k) for i in range(n)]
            actual=direct_pairs(cols)
            for s,t in product(range(8),repeat=2):
                if s&t:continue
                w=find_pair(cols,s,t)
                assert (w is not None)==((s,t) in actual)
                if w is not None:
                    c,d=w
                    assert not c&d and (c&7,d&7)==(s,t) and not linear(cols,c)
                    affirmative+=1
                targets+=1
            instances+=1
    return instances,targets,affirmative


def dense_tests():
    rng=Random(74929)
    total=0
    for r,h in ((3,0),(2,1),(1,2),(0,3)):
        for _ in range(16):
            n,k=5,3
            cols=[rng.randrange(1<<k) for i in range(n)]
            P=[rng.randrange(1<<n) for i in range(r)]
            Q=[rng.randrange(1<<n) for i in range(h)]
            aug=[1<<(j+k) for j in range(r)]+[linear(cols,p) for p in Q]
            aug.extend(c|(sum(((p>>i)&1)<<(j+k) for j,p in enumerate(P))) for i,c in enumerate(cols))
            cycles,cuts=known_words(cols)
            for s in range(1<<r):
                for t in range(1<<h):
                    expected=any(not c&d and all(((c&p).bit_count()%2)==(s>>i&1) for i,p in enumerate(P))
                                 and all(((d&q).bit_count()%2)==(t>>i&1) for i,q in enumerate(Q))
                                 for c in cycles for d in cuts)
                    assert expected==(find_pair(aug,s,t<<r) is not None)
                    total+=1
    return total


def four_ports():
    spaces={frozenset(span(c)) for k in range(5) for c in combinations(range(1,16),k)}
    accepted={k for k in spaces if any(s in k and all((w&t).bit_count()%2==0 for w in k)
                                         for s,t in ((1,4),(3,12)))}
    allowed=set()
    for h in spaces:
        for l in spaces:
            if len(h)==8 and l<=h:
                f=frozenset(k for k in spaces if k&h==l)
            elif len(h)==2 and l>=h:
                f=frozenset(k for k in spaces if span(k|h)==l)
            else:
                continue
            if f and f<=accepted:allowed.add(f)
    union=set().union(*allowed)
    assert (len(spaces),len(accepted),len(allowed),len(union))==(67,9,2,5)
    assert all(len(k)==4 for k in accepted-union)
    return len(spaces),len(accepted),len(union)


def legal_words(rows):
    result=[]
    for w in range(1<<len(rows)):
        y=sum(((a&w).bit_count()%2)<<i for i,a in enumerate(rows))
        if not w&y:
            result.append(tuple(((w>>i)&1)|(((y>>i)&1)<<1) for i in range(len(rows))))
    return result


def split_glue(l,r):
    out=[(x>>1)^((r[0]>>1)<<(len(l)-1) if x&1 else 0) for x in l[1:]]
    out.extend(((x>>1)<<(len(l)-1))^(l[0]>>1 if x&1 else 0) for x in r[1:])
    return out


def split_tests():
    c=tuple((1<<((i-1)%6))|(1<<((i+1)%6)) for i in range(6))
    rr=local_complement(c,0)
    h=split_glue(c,rr)
    assert h==[546,5,10,20,552,593,160,320,640,305]
    assert recover(c) is not None and recover(rr) is not None and recover(h) is None
    rng=Random(65834)
    cases=[(c,rr)]
    for _ in range(24):
        sides=[]
        for n in (4,5):
            g=[0]*n
            for j in range(1,n):
                i=rng.randrange(j);g[i]|=1<<j;g[j]|=1<<i
            for i,j in combinations(range(n),2):
                if rng.randrange(5)==0:g[i]|=1<<j;g[j]|=1<<i
            sides.append(g)
        cases.append(sides)
    total=0
    for l,r in cases:
        wl,wr=legal_words(l),legal_words(r)
        assert {w[0] for w in wl}=={0,1,2}=={w[0] for w in wr}
        predicted={a[1:]+b[1:] for a in wl for b in wr if (0,2,1)[a[0]]==b[0]}
        actual=set(legal_words(split_glue(l,r)))
        assert predicted==actual
        total+=len(actual)
    return len(cases),total


if __name__=='__main__':
    print('matrices, state requests, constructed witnesses',state_tests())
    print('dense tagged requests',dense_tests())
    print('four-port spaces, accepted, covered by single projections',four_ports())
    print('split joins and complete reconstructed word lists',split_tests())
