"""Check actual selector coins and every surviving projection in small dimensions."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from random import Random

from recovering_a_passive_parity_as_the_number_of_witnesses_grows import (
    HashBody, alphabet, convert, decode, kinds, parity, public_rows, verify,
)
from testing_the_pooled_coefficients_on_visible_rows import W, directions, history, join, shifted


def sign(x):
    return 1-2*parity(x)


def character(out, target):
    mask, bit = out
    return sign(bit)*prod_signs(mask, target)


def prod_signs(row, target):
    return (-1)**sum(parity(x&y) for x,y in zip(row,target,strict=True))


def frame0(B):
    # Enumerate the column image after normalizing RHS via B * ones.
    W0 = {join(B,j) for j in range(1<<len(B))}
    direction = join(B,(1<<len(B))-1)
    return W0, direction


def physical():
    rng = Random(1830)
    model = HashBody(3,[c for c in alphabet(3)
                        if sum((j<0)<<i for i,j in enumerate(c)) not in W])
    blank = HashBody(3, ())
    negative = HashBody(3,alphabet(3))
    assert tuple(i for i in range(8) if model.verified(i))==W
    tags = tuple(model.field.tag(x,model.t) for x in W)
    dirs = directions()
    counts = Counter()
    trial = 0
    # Translated direction with y=x_* loses rank. The two coefficients
    # should agree even when raw RHS signs visibly disagree.
    sample = (4,1,1,2,(3,))
    assert shifted(sample)==(4,1,0,2,(0,))
    assert all(decode(model,(join(tags,j),)) in W for _,_,_,j,_ in dirs)
    for m in range(8):
        for z in range(2):
            width = 7 if m==0 else m
            control = 3 if m==0 else 4+z
            full = tuple(((3*i+z+1)*7)%16 for i in range(7))
            if m==2:
                full = (3,6) + full[2:]
            rows = full[:m]
            h = rng.getrandbits(model.D)
            hist = blank.history(width,control,full,h,z)
            # Even unused rows are read by the hostile reply.
            b = int((sum((i+1)*w for i,w in enumerate(hist))%7) in (1,3,5))
            arm = public_rows(model,None,hist)[b]
            neg = public_rows(negative,None,hist)[b]
            for x,t in zip(W,tags,strict=True):
                hit = all(parity(j & (2*x+1))==0 for j in rows)
                predicted = hit and b==z^parity(h&t)
                got = verify(model,hist,b,arm,blank.complete(hist,b,[x]))
                assert got==predicted
                assert not verify(negative,hist,b,neg,blank.complete(hist,b,[x]))
                counts['rejected'] += 1
                counts['accepted'] += int(got)
                counts['checked'] += 1
            for kind in kinds(4):
                k,r,w = kind
                for _ in range(5):
                    B = tuple(rng.getrandbits(m) for j in range(k-1))
                    image,direction = frame0(B)
                    if len(image)!=1<<r:
                        tape = iter((*B,h,*([5]*r),b))
                        out = convert(blank,arm,b,kind,lambda _:next(tape))
                        assert out==((h,*([5]*r)),b) and next(tape,None) is None
                        counts['replacement'] += 1
                        continue
                    v = rng.getrandbits(m)
                    tape = iter((*B,v))
                    out = convert(blank,arm,b,kind,lambda _:next(tape))
                    first = join(rows,v)
                    assert out[0][0] == h^(first&~1)
                    assert {join(out[0][1:],i) for i in range(1<<r)}=={
                        join(rows,a)>>1 for a in image}
                    if w and direction:
                        # For the normalized sampled basis an odd row
                        # means its first frame column is the column sum.
                        assert out[0][1]==join(rows,direction)>>1
                        assert out[1]==(b^z^(k+1)^first^join(rows,direction))&1
                    counts['sampled'] += 1

            if m>2:
                continue
            # Sum emitted characters with the actual random tape. No
            # claim of uniformity conditional on a particular matrix.
            columns, _ = history(rows, dirs)
            totals = Counter()
            for k in range(1,5):
                for B in product(range(1<<m),repeat=k-1):
                    image,direction = frame0(B)
                    r = len(image).bit_length()-1
                    for v in range(1<<m):
                        for w in range(1+bool(r)):
                            tape = iter((*B,v))
                            out = convert(blank,arm,b,(k,r,w),lambda _:next(tape))
                            for key in dirs:
                                if key[:3]==(k,r,w):
                                    totals[key] += character(out,(join(tags,key[3]),*key[4]))
                    if not r:
                        continue
                    options = [(j,raw) for size,t,w,j,raw in dirs if (size,t,w)==(k,r,1)]
                    for j,raw in options:
                        key = (k,r,1,j,raw)
                        zero = shifted(key)[-1]
                        sums = []
                        for w,Y in enumerate((zero,raw)):
                            total = 0
                            for v in range(1<<m):
                                tape = iter((*B,v))
                                out = convert(blank,arm,b,(k,r,w),lambda _:next(tape))
                                total += character(out,(join(tags,j),*Y))
                                counts['characters'] += 1
                            sums.append(total)
                        assert sums[0]==sums[1]
                        trial += 1
                        if key==sample:
                            counts['drop'] += 1
            for key, column in columns.items():
                k,r,w,j,raw = key
                # Missing rank contributes a fair sign of mean zero.
                predicted = column * sign(b^z) * sign(h & join(tags,j))
                assert totals[key] == (1<<(m*k))*predicted
                counts['column'] += 1
    assert counts['accepted'] and counts['replacement'] and counts['drop']
    print("signed names, rows",model.n,len(model.base),"pooled sign pairs",trial,dict(counts))


def projection():
    # Nonuniform conditional label means, including an exact endpoint.
    N = 8
    s = 3
    matrices = list(product(range(N),repeat=2))
    passed = pure = biased = 0
    for num in (0,1,63,4096,None):
        # Label is s except for a rare flip on x=0.
        mean = [sign(s&x)*(1-2*(F(int(x==0),num+1) if num is not None else F(0))) for x in range(N)]
        a = sum(sign(x&s)*y for x,y in enumerate(mean))/N
        if a!=1:
            biased += 1
        residues = []
        for rows in matrices:
            if prod_signs(rows,(s,0)) != -1 or prod_signs(rows,(0,s)) != -1:
                continue
            signal = [sum(sign(v)*mean[x^join(rows,v)] for v in range(4))/4
                      for x in range(N)]
            assert sum(sign(x&s)*z for x,z in enumerate(signal))/N==a
            R = sum((z-sign(x&s)*a)**2 for x,z in enumerate(signal))/N
            residues.append(R)
            if a==1:
                assert not R
                pure += 1
            else:
                Q = [F(1+t*sign(x&s)*a,2*N) for x in range(N) for t in (1,-1)]
                P = [F(1+t*signal[x],2*N) for x in range(N) for t in (1,-1)]
                m2 = sum(p*p/q for p,q in zip(P,Q,strict=True))
                assert m2 == 1+R/(1-a*a)
                # Direct square likelihood on a two-example block.
                assert sum((P[i]*P[j])**2/(Q[i]*Q[j])
                           for i,j in product(range(2*N),repeat=2))==m2*m2
            passed += 1
        assert len(residues)==len(matrices)//4
        assert 4*sum(residues)<=len(residues)*(1-a*a)
    assert pure
    print("surviving projections",passed,"noiseless",pure,"noisy tables",biased)


if __name__ == "__main__":
    physical()
    projection()
