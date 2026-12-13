"""Small public affine covers from high-dimensional uniform proposals.

Rows and vectors are binary integers. columns contains the reduced columns
after eliminating a twin per packet. No chosen normalized word enters.
"""

from itertools import combinations
from random import Random



def evaluate(columns,x):
    y = 0
    while x:
        bit = x & -x
        y ^= columns[bit.bit_length()-1]
        x ^= bit
    return y


def reduce(v,tag,basis):
    while v:
        power = v.bit_length()-1
        if power not in basis:
            break
        row,val = basis[power]
        v ^= row
        tag ^= val
    return v,tag


def preimage(columns,sigma,directions):
    """Return one solution, homogeneous kernel and an information set of H."""
    bas,relations = {},[]
    for j,col in enumerate(columns):
        v,z = reduce(col,1<<j,bas)
        if v:
            bas[v.bit_length()-1] = v,z
        else:
            relations.append(z)
    v,y = reduce(sigma,0,bas)
    if v:
        return None
    H = {}
    for c in relations:
        w,_ = reduce(c,0,H)
        assert w
        H[w.bit_length()-1] = w,0
    for col in directions:
        residue,lift = reduce(col,0,bas)
        if residue:
            raise ValueError("address directions must be in the printed image")
        w,_ = reduce(lift,0,H)
        if w:
            H[w.bit_length()-1] = w,0
    return y,relations,sum(1<<i for i in H)


def form(j,y,relations):
    return ((y>>j)&1) | sum(((z>>j)&1)<<(a+1) for a,z in enumerate(relations))


def sparse_leftovers(outside,y,relations,misses,trial,stats):
    """Enumerate low basis restrictions of the affine forms outside the envelope.

    For a feasible word with at most misses ones outside, some basis has
    at most trial ones before more than floor(misses/(trial+1)) bases are
    removed. Its values fix the entire remainder. Earlier positions cost
    at most one each. No division by the number of witnesses is used.
    """
    pending = {j:form(j,y,relations) for j in outside}
    stats.update(blocks=0,patterns=0)
    for _ in range(misses//(trial+1)+1):
        pivots = {}
        block = []
        for j,a in pending.items():
            v,_ = reduce(a,0,pivots)
            if v:
                pivots[v.bit_length()-1] = v,0
                block.append(j)
        stats["blocks"] += 1
        for hits in range(min(trial,len(block))+1):
            for positions in combinations(block,hits):
                stats["patterns"] += 1
                fixed = {0:(1,1)}
                for j in block:
                    v,rhs = reduce(pending[j],int(j in positions),fixed)
                    if not v:
                        if rhs:
                            break
                    else:
                        fixed[v.bit_length()-1] = v,rhs
                else:
                    sol = 0
                    for i,(v,z) in sorted(fixed.items()):
                        if (v&sol).bit_count()%2!=z:
                            sol |= 1<<i
                    assert sol&1
                    yield y^evaluate(relations,sol>>1)
        for j in block:
            del pending[j]
        if not block:
            return


def projected(columns,sigma,directions,misses,trial,budget,stats):
    chart = preimage(columns,sigma,directions)
    if chart is None:
        return None
    y,kernel,info = chart
    stats.update(b=len(kernel),h=info.bit_count())
    outside = [i for i in range(len(columns)) if not (info>>i)&1]
    for z in sparse_leftovers(outside,y,kernel,misses,trial,stats):
        assert evaluate(columns,z)==sigma
        if z.bit_count()<=budget:
            return z
    return None


def public_test(columns,sigma,directions,N,trial,stats):
    """One public decision on a candidate direction space.

    The shift (center) of the affine space is not needed. Return the
    normalized certificate, or decline. trial is fixed as N grows.
    """
    if N%8 or trial<0:
        raise ValueError("parameters")
    chart = preimage(columns,sigma,directions)
    if chart is None:
        return None
    _,kernel,info = chart
    h,b = info.bit_count(),len(kernel)
    margin = N//(128*(b+1))
    e = N//4+margin-h
    if e<0:
        return None
    cap = h+e+(b+1)*(e//(trial+1))
    if 128*cap>41*N:
        return None
    return projected(columns,sigma,directions,e,trial,cap,stats)


def span(rows):
    a = {0}
    for x in rows:
        a |= {y^x for y in a}
    return a


def test():
    trials = tight = 0
    rng = Random(53013)
    for n in range(4,13):
        for _ in range(120):
            cols = [rng.randrange(1<<(n-2)) for i in range(n)]
            dirs = [evaluate(cols,rng.randrange(1<<n)) for i in range(rng.randrange(n))]
            sigma = evaluate(cols,rng.randrange(1<<n))
            y,null,info = preimage(cols,sigma,dirs)
            addr = span(dirs)
            words = [x for x in range(1<<n) if evaluate(cols,x)==sigma]
            assert len(words)==1<<len(null)
            expected = {x&info for x in range(1<<n) if evaluate(cols,x) in addr}
            assert len(expected)==len(addr)*len(words)==1<<info.bit_count()
            e = min((x&~info).bit_count() for x in words)
            for c in range(3):
                st = {}
                cap = info.bit_count()+e+(len(null)+1)*(e//(c+1))
                answer = projected(cols,sigma,dirs,e,c,cap,st)
                assert answer in words and answer.bit_count()<=cap
                assert st["blocks"]<=1+e//(c+1)
                tight += int(answer.bit_count()==cap)
                trials += 1
    # Invertible, regular controls at the critical rank with a public support.
    for n in (128,256,512,1024):
        cols = [sum(1<<((j+i)%n) for i in range(3)) for j in range(n)]
        z = (1<<(n//16))-1
        sigma = evaluate(cols,z)
        aligned = public_test(cols,sigma,cols[:n//4],n,0,{})
        missed = public_test(cols,sigma,cols[-n//4:],n,0,{})
        assert aligned==z and missed is None  # the disjoint trial allows no ones per basis
        far = evaluate(cols,(1<<(n//2))-1)
        assert public_test(cols,far,cols[:n//4],n,0,{}) is None
    print("affine tests, cap attained, critical rank pairs",trials,tight,4)


if __name__=="__main__":
    test()
