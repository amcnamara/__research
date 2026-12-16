"""Adaptive indexed queries on the same physical mask.

Exhaust the small restrictions, test the parity exception and hit
every target after adversarially deleting a set of free positions.
"""

from collections import Counter
from functools import cache
from itertools import product
from random import Random

from check_free_bits_in_a_frozen_signed_proof import tag, untag


def parity(mask):
    return sum(mask) % 2


def choice(mask):
    return (parity(mask),parity(mask[:4]))


def valid(c, x):
    # One validity test per proposal with at most two adaptive probes
    # at a line. The parity checks read separate pairs at separate indices.
    if c == (0,0):
        return False
    if c == (0,1):
        return not any(x[i]^x[i+1] for i in range(0,len(x),2))
    if c == (1,0):
        return x[1 if x[0] else 2] == 0
    if c == (1,1):
        return x[4]==0 and x[6 if x[5] else 7]==1
    raise AssertionError


def cnf(c,n):
    # Independently derive the forbidden leaves as partial assignments.
    if c == (0,0):
        return [{}]
    if c == (0,1):
        return [{i:b,i+1:b^1} for i in range(0,n,2) for b in (0,1)]
    if c == (1,0):
        return [{0:1,1:1},{0:0,2:1}]
    if c == (1,1):
        return [{4:1},{5:1,6:0},{5:0,7:0}]
    raise AssertionError


def partition():
    n,k = 8,2
    words = list(product((0,1),repeat=n))
    codes = list(product((0,1),repeat=2))
    for c in codes:
        forbidden = cnf(c,n)
        for x in words:
            assert valid(c,x) == (not any(all(x[i]==b for i,b in p.items()) for p in forbidden))
    # The width-2 formula does not have subcube validity.
    x,y = words[0],words[-1]
    assert valid((0,1),x) and valid((0,1),y)
    assert not valid((0,1),words[1])
    errors = {x for x in words if valid(choice(x),x)}
    seen = {x for x in words if any(valid(c,x) for c in codes)}
    assert len(errors)<len(seen)
    shapes,leaves,small,charged = 0,0,0,0
    tally = Counter()
    @cache
    def tree(c,cube):
        if all(valid(c,x)==valid(c,cube[0]) for x in cube):
            return 0, (cube,)
        best = None
        for i in range(n):
            lo = tuple(x for x in cube if not x[i])
            hi = tuple(x for x in cube if x[i])
            if lo and hi:
                a,u = tree(c,lo)
                b,v = tree(c,hi)
                if best is None or 1+max(a,b) < best[0]:
                    best = 1+max(a,b),u+v
        return best

    for free in words:
        buckets = {}
        for x in words:
            key = tuple(x[i] for i,b in enumerate(free) if not b)
            buckets.setdefault(key,[]).append(x)
        shapes += len(buckets)
        bad = Counter()
        payer = set()
        good = 0
        for c in codes:
            for raw in buckets.values():
                depth, cells = tree(c,tuple(raw))
                tally[depth] += 1
                assert sum(map(len,cells))==len(raw)
                distance = min(sum(free[:4]),sum(free[4:]))
                if depth>=distance:
                    bad[c]+=len(raw)
                    small+=1
                    continue
                for cell in cells:
                    assert len(cell)>=2**k
                    if not valid(c,cell[0]):
                        continue
                    assert all(valid(c,x) for x in cell)
                    leaves+=1
                    # Split each accepting leaf into fixed k-faces.
                    open_bits = [next(i for i in group if len({x[i] for x in cell})>1)
                                 for group in [range(4),range(4,8)]]
                    assert len(open_bits)==k
                    parts = {}
                    for x in cell:
                        key = tuple(x[i] for i in range(n) if i not in open_bits)
                        parts.setdefault(key,[]).append(x)
                    for group in parts.values():
                        assert len(group)==2**k
                        assert {choice(x) for x in group} == set(codes)
                        y = next(x for x in group if choice(x)==c)
                        assert y in errors and y not in payer
                        payer.add(y)
                        charged += 1
                        good += len(group)
        assert len(seen)<=sum(bad.values())+good
        assert good==len(payer)*2**k and len(payer)<=len(errors)
    assert shapes==3**n and sum(tally.values())==4*shapes
    print("masks",len(words),"valid",len(seen),"selected",len(errors),
          "restrictions",shapes,"bad",small,"large leaves",leaves,
          "charged k-faces",charged,"depths",sorted(tally.items()))


def covered(mask, r):
    return not any(parity(mask[i:i+r]) for i in range(0,len(mask),r))


def scanner(z):
    p = 0
    states = [0]
    for i in range(0,len(z),2):
        a,b = z[i:i+2]
        if a!=b:
            assert a==1
            return states,not p
        p^=a
        states.append(p)
    raise AssertionError


def indexed(mask, r, pos):
    # Access only the current block. At every boundary it starts at zero.
    start = pos-pos%r
    return parity(mask[start:pos])


def proof(mask, r):
    run = [indexed(mask,r,j) for j in range(len(mask)+1)]
    return run[-1]==0 and all((run[i]^b)==run[i+1] for i,b in enumerate(mask))


def parity_cases():
    probes, sharp, repairs = 0,0,0
    n = 12
    for w in (1,2,3,4,5,6,11,12):
        ok = 0
        for x in product((0,1),repeat=n):
            data = bytes(t for b in x for t in (b,b))+b"\1\0\1"
            y = tag(b"\1\0")+tag(data)+b"\1"*(2*n+2)
            _,z = untag(y)
            z,time = untag(z)
            history,early = scanner(z)
            assert early == (parity(x)==0) and len(time)==2*n+2
            assert proof(x,w)==covered(x,w)
            if proof(x,w):
                ok+=1
                assert early and parity(x)==0
                for i,value in enumerate(history):
                    assert indexed(x,w,i)==value
                    probes += i%w
            elif early:
                repairs += 1
            # With a parity checkpoint per completed block even a
            # long history is locally printable. Only one read index
            # among each sequence of checkpoints is needed per state.
            checkpoint = [history[i] for i in range(0,n+1,w)]
            assert [checkpoint[i // w] ^ indexed(x,w,i) for i in range(n+1)] == history
            assert (history[-1]==0)==early
        assert ok==2**(n-(n+w-1)//w)
        sharp+=ok
    print("zero parity histories",sharp,"charged probes",probes,
          "even total with an intermediate failure",repairs)


def inner(a):
    # Reduce both tails of the binary inner code by conditional expectation.
    A = 2**a
    penalty = [[1,1] for _ in range(1,A)]
    def marginal(h):
        return sum(p[(h&z).bit_count()%2] for z,p in enumerate(penalty,1))
    result = []
    for _ in range(64*a):
        h=min(range(A),key=marginal)
        for i in range(1,A):
            penalty[i-1][(i&h).bit_count()%2]*=2
        result.append(h)
    assert max(max(p) for p in penalty) < 2**(48*a)
    return result


def build(b):
    # Bit 0 computes total parity. Pack the other b−1 bits into
    # coefficients over GF(2^a), using the first feasible a.
    a = 1
    while a*2**a < 2*(b-1):
        a+=1
    A=2**a
    poly={1:3,2:7,3:11,4:19,5:37,6:67}[a]
    def mul(x,y):
        ans=0
        while y:
            if y&1:
                ans^=x
            y>>=1
            x*=2
            if x>=A:
                x^=poly
        return ans
    assert all(len({mul(i,j) for j in range(A)})==A for i in range(1,A))
    probes=inner(a)
    columns=[]
    for point in range(A):
        leading=1
        symbols=[]
        for j in range(b-1):
            if j and j%a==0:
                leading=mul(leading,point)
            symbols.append(mul(leading,1<<(j%a)))
        for h in probes:
            columns.append(1 | sum(((symbol&h).bit_count()%2)<<(i+1)
                                   for i,symbol in enumerate(symbols)))
    return columns


def distance(cols,b):
    freq = Counter(cols)
    return min((sum(n for x,n in freq.items() if (x&z).bit_count()%2),z)
               for z in range(1,2**b))


def extend(columns, free, b):
    # Recover b pivot positions after adversarial erasures.
    span={0:()}
    for j in free:
        col=columns[j%len(columns)]
        if col not in span:
            span.update({x^col:p+(j,) for x,p in span.items()})
        if len(span)==2**b:
            break
    assert len(span)==2**b
    return span


def count_punctures():
    for b in range(2,15):
        columns=build(b)
        dist,_=distance(columns,b)
        assert dist*8>=len(columns)
    print("13 full binary distances, last",dist,len(columns))
    rng=Random(161226)
    for b,w in [(4,3),(7,4)]:
        W=4*w+1
        base=build(b)
        r=(32768*b*W+len(base)-1)//len(base)
        size=len(base)*r
        assert size//(1280*W)>=25*b
        live=[i for i in range(size) if rng.randrange(20*W)==0]
        dist,z=distance([base[i%len(base)] for i in live],b)
        # The accepted depth threshold is one thirty-second of pL.
        # Erase positions in a minimum-weight word first.
        t=(size+640*W-1)//(640*W)
        assert dist>t
        live.sort(key=lambda i: (base[i%len(base)]&z).bit_count()%2, reverse=True)
        remaining=live[t:]
        span=extend(base,remaining,b)
        raw=rng.randbytes(size)
        root=0
        for i,x in enumerate(raw):
            if x&1:
                root^=base[i%len(base)]
        for target in range(1<<b):
            changes=span[root^target]
            answer=root
            for i in changes:
                assert i in remaining and i not in live[:t]
                answer^=base[i%len(base)]
            assert answer==target
        print("positions",size,"reads",w,"stars",len(live),"minimum",dist,
              "erased",t,"targets",len(span))


if __name__ == "__main__":
    partition()
    parity_cases()
    count_punctures()
