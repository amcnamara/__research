"""Check the two-sample likelihood argument and exercise the direct readers."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import isqrt
from random import Random

from check_every_small_affine_pin_on_a_diluted_prism_cut import flats
from check_hidden_walsh_queries_at_prism_colors import all_masks, walsh
from nonzero_multiplicity_on_the_hidden_matching_boundary import live, parity


def column(flat, off, supports, W, d):
    """Omit only the rare live zero. Use 0 for the off arm, -1 for failure."""
    points = list(flat - {0}) + ([0] if off else [])
    if not points:
        return [(-1, F(1), tuple(F(1) for _ in supports))]
    def target(x, a):
        return W + (parity(a, x) == d) if x else 1
    Z = {a:sum(target(x,a) for x in points) for a in supports}
    B = sum(2*W+1 if x else 2 for x in points)
    out = []
    for x in points:
        ref = F(2*W+1 if x else 2, B)
        ratios = tuple(F(target(x,a),Z[a])/ref for a in supports)
        out.append((x,ref,ratios))
    assert sum(p for _,p,_ in out)==1
    for j in range(len(supports)):
        assert sum(p*r[j] for _,p,r in out)==1
        assert sum(p*(r[j]-1)**2 for _,p,r in out) <= F(1,W*W)
    return out


def adaptive(m, r, W, d):
    supports = all_masks(m)
    D = len(supports)
    M = 1<<(m-r)
    eligible = [S for S in flats(m) if not S or len(S)>=M]
    calls = [column(S,o,supports,W,d) for S in eligible for o in range(2)]
    # Maximize the two-step mixture moment by backward induction. Each
    # observed first outcome gets its own optimal second address.
    extensions = {}
    worst = F(0)
    for outcomes in calls:
        total = F(0)
        for _,p,weights in outcomes:
            if weights not in extensions:
                start = (sum(weights)/D-1)**2
                scale = sum(w*w for w in weights)
                best = F(0)
                for second in calls:
                    value = F(0)
                    for _,q,factors in second:
                        add = sum(w*z for w,z in zip(weights,factors,strict=True))/D
                        value += q*(add-1)**2
                    assert 0 <= value-start <= F(2<<r,W*W*D*D)*scale
                    best = max(best,value)
                extensions[weights] = best
            total += p*extensions[weights]
        worst = max(worst,total)
    assert 0<worst<=F(4,M)*((1+F(1,W*W))**2-1)
    print('Adaptive second-moment m r W d addresses initial ratio vectors maximum',
          m,r,W,d,len(calls),len(extensions),float(worst),flush=True)


def restrictions(m, r, W):
    """Pin the high r bits through zero. Project all legal hidden signs."""
    M = 1<<(m-r)
    total = 0
    for a,d in product(all_masks(m), range(2)):
        raw = [live(m,a,d,W.bit_length()-1,x) for x in range(M)]
        counts = walsh(raw)
        recovered = []
        for f,T in enumerate(counts):
            # Twice the residual count. Valid also for a singleton.
            residual = 2*T - 2*W*(M*(f==0)-1) - M*(f==0)
            assert residual == (-1)**d * M*(f==a%M)
            if residual:
                recovered.append((f,int(residual < 0)))
            total += 1
        assert recovered==[(a%M,d)]
        if M==1:
            assert bool(sum(raw))==bool(1-d)
        elif d==0:
            assert F(raw[0],sum(raw))>=F(1,2*W*M)
        else:
            assert raw[0]==0
    return total


def filtered(M, W, rows):
    # One pass through actual samples. Returned pairs are frequency and sign.
    hist = [0]*M
    for x in rows:
        if x:
            hist[x] += 1
    kept = sum(hist)
    # Multiply the centered sum by M-1 to keep every comparison integral.
    return [(f,int(z<0)) for f,y in enumerate(walsh(hist)) if f
            and 8*W*abs(z:=(M-1)*y+kept) >= len(rows)*(M-1)]


def sample(rng, W, M, b, d):
    # Simulate the whole live oracle from integer multiplicities, not an
    # observation of the latent arm. No live caller sees this inner loop.
    while True:
        x = rng.randrange(M)
        if rng.randrange(W+1) < W*bool(x)+(parity(x,b)==d):
            return x


def centers(M, W):
    trials=0
    for b,d in product(range(1,M),range(2)):
        truth = [int(parity(b,x)==d)+W*bool(x) for x in range(M)]
        full = [x for x,w in enumerate(truth) for _ in range(w)]
        assert filtered(M,W,full)==[(b,d)]
        z = truth[:]
        z[0] = 0
        for f,y in enumerate(walsh(z)):
            if not f:
                continue
            signal = F((M-1)*y+sum(z),(M-1)*sum(truth))
            if b==f:
                assert signal*(-1)**d >= F(1,4*W)
            else:
                assert abs(signal) <= F(1,32*W)
            trials+=1
    return trials


def simulate_search(K, candidates, oracle):
    """One integer-amplitude attempt and an explicit check of its success."""
    assert len(candidates)<=K and K>=16 and not K&(K-1)
    marked = {i for i,p in enumerate(candidates) if oracle(p)}
    assert len(marked)<=1
    v = [1]*K
    steps = isqrt(K)//2
    for _ in range(steps):
        for i in marked:
            v[i] *= -1
        twice = 2*sum(v)
        v = [twice-K*w for w in v]
    p = F(sum(v[i]**2 for i in marked),sum(w*w for w in v))
    assert p>F(2,5) if marked else p==0
    return 2*steps+1,p


def empirical():
    rng = Random(7044881)
    # The basis is fixed for this finite test. b=0 is tested separately
    # on the exact-count path since sampling discards that projection.
    M = 4096
    for W in (1,2,8):
        for d in (0,1):
            b = rng.randrange(1,M)
            large = [sample(rng,W,M,b,d) for _ in range(1200*W*W)]
            assert filtered(M,W,large)==[(b,d)]
            used = 512*W*W
            table = filtered(M,W,large[:used])
            assert (b,d) in table
            truth = [int(parity(b,x)==d)+W*bool(x) for x in range(M)]
            counts = walsh(truth)
            def negative(pair):
                f,_ = pair
                return 2*(counts[f]+W)<0
            assert any(map(negative,table))==bool(d)
            cap = 32
            calls,p = simulate_search(cap,table,negative)
            print('Filter M W d empirical rows, list size, padded size, coherent calls, success',
                  M,W,d,used,len(table),cap,calls,float(p),flush=True)


if __name__=="__main__":
    for W,r,d in product((1,8),(0,1,2),range(2)):
        adaptive(3,r,W,d)
    for M in (64,128):
        print('Checked threshold M, all signs and probes',M,
              sum(centers(M,W) for W in (1,2,16)))
    print('Subspace count replies',
          sum(restrictions(8,r,W) for W in (1,2,256) for r in range(9)))
    empirical()
