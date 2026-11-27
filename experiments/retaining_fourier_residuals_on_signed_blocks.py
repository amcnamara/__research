"""Walsh output versus local decoder changes with the label residual retained."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations
from math import comb


def parity(x):
    return x.bit_count() & 1


def syndromes(columns):
    return [sum_columns(columns, z) for z in range(1 << len(columns))]


def sum_columns(columns, z):
    result = 0
    for j,c in enumerate(columns):
        if z >> j & 1:
            result ^= c
    return result


def instance(edges, colors, num_sites, targets, ratio=2):
    m = len(edges)
    boundary = syndromes([(1<<i) ^ (1<<j) for i,j in edges])
    cols = [boundary[1<<i] | (1<<(num_sites+c)) for i,c in enumerate(colors)]
    full = syndromes(cols)
    leaders = {}
    for z,s in enumerate(boundary):
        if s not in leaders or (z.bit_count(), z) < (leaders[s].bit_count(), leaders[s]):
            leaders[s] = z
    mask_r = (1<<num_sites)-1
    def decoder(s):
        return leaders[s & mask_r]
    # Relative amplitudes 1 : 1/ratio make all probability comparisons rational.
    amps = [(-1)**parity(targets&z)*ratio**(m-z.bit_count()) for z in range(1<<m)]
    norm = sum(x*x for x in amps)
    enc = {(s,z^decoder(s)):z for z,s in enumerate(full)}
    assert len(enc) == len(amps)
    d = num_sites+max(colors)+1
    prob = []
    for word in range(1<<d):
        by_residual = defaultdict(int)
        for (s,r),z in enc.items():
            by_residual[r] += amps[z]*(-1)**parity(s&word)
        prob.append(F(sum(a*a for a in by_residual.values()),norm*(1<<d)))
    assert sum(prob) == 1
    return full,cols,amps,norm,decoder,prob,boundary


def check(edges,colors,n,target):
    full,cols,amps,norm,decoder,probs,boundary = instance(edges,colors,n,target)
    checks = blocked = 0
    for u in set([0]+cols+[x^y for x,y in combinations(cols,2)]):
        direct = sum(p*(-1)**parity(w&u) for w,p in enumerate(probs))
        estimate = F()
        for z,s in enumerate(full):
            h = decoder(s)^decoder(s^u)
            zz = z^h
            if full[h] == u:
                estimate += F(amps[z]**2, norm)*F(2*amps[z]*amps[zz],
                                                    amps[z]**2+amps[zz]**2)
        assert direct == estimate
        checks += 1
    for i,col in enumerate(cols):
        bad_mass = F()
        for z,s in enumerate(full):
            a,b = decoder(s),decoder(s^col)
            if a^b == 1<<i:
                continue
            assert not (a^b) & (1<<i)
            triggered = z if (z^a)&(1<<i) else z^(1<<i)
            r = triggered ^ decoder(full[triggered])
            # Every nonempty minimal even subset in a loopless graph is a cycle.
            sub = [j for j in range(1,len(full)) if boundary[j]==0 and j&r==j]
            cycles = [j for j in sub if j&(1<<i) and not any(k!=j and k&j==k for k in sub)]
            assert any(2*(c&triggered).bit_count() >= c.bit_count() for c in cycles)
            bad_mass += F(amps[z]**2,norm)
            blocked += 1
        score = sum(p*(-1)**(parity(w&col)^((target>>i)&1)) for w,p in enumerate(probs))
        assert score >= F(4,5) - 2*bad_mass
    return checks,blocked


if __name__ == "__main__":
    edges=[(0,1),(1,2),(2,0),(2,3),(3,0)]
    checks=blocked=0
    for target in range(1<<len(edges)):
        a,b=check(edges,[0,1,0,1,1],4,target)
        checks+=a
        blocked+=b
    for k in (1,2):
        l=2*k+1
        cycle=[(i,(i+1)%l) for i in range(l)]
        _,cols,_,_,_,p,_=instance(cycle,list(range(l)),l,5)
        for j,col in enumerate(cols):
            corr=sum(prob*(-1)**(parity(w&col)^((5>>j)&1)) for w,prob in enumerate(p))
            assert corr==F(4,5)*(1-comb(2*k,k)*F(4,25)**k)
    print(f"{checks} exact residual Fourier character comparisons, {blocked} "
          "edge-toggle cycle witnesses and 8 odd-cycle scores")
