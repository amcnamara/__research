"""Exact rational updates against the population and a common filter at both scales."""
from itertools import product
from math import log


def payoff(j,B,m,M,force):
    if force:
        return 2*((2*B-j)**m-(2*B-2*j)**m)*(2*B)**(M-m)
    return m*j*(B-j)**(m-1)*B**(M-m)


def learn(M,force,B=64,T=256,rate=8):
    # Every grid point has the same payoff denominator D. W stores
    # unnormalized weights with denominator (D*rate)^step.
    D = (B<<force)**M
    P = [[payoff(j,B,m,M,force) for m in range(1,M+1)]
         for j in range(B+1)]
    W = [1]*M
    played = [0]*M
    draws = []
    for _ in range(T):
        j = max(range(B+1),key=lambda v:sum(x*w for x,w in zip(P[v],W)))
        draws.append(j)
        W = [w*(rate*D-x) for w,x in zip(W,P[j])]
        played = [a+x for a,x in zip(played,P[j])]
    # The time-averaged row and the last normalized weights bracket the
    # exact optimum on this grid. A common probability per round is crucial.
    upper = max(sum(w*x for w,x in zip(W,v)) for v in P)
    lower = min(played)
    pure = max(min(v) for v in P)
    assert upper*T>=sum(W)*lower
    if M==2:
        target = 2/3 if force else .5
    if M==3:
        target = 4/7 if force else 1-3**(-.5)
    if M<=3:
        assert lower/(T*D)<=target+1e-12
        assert upper/(sum(W)*D)+M/B>=target
    if M==12:
        # Even the continuum of single probabilities cannot reach this.
        # Test p on m=1 below cutoff, m=12 above it.
        if force:
            assert 3*lower>T*D and 6*5**12<6**12
        else:
            assert 25*lower>6*T*D and 12*19**11<25**11
    mix = lower/(T*D)
    print("grid",M,force,"pure",round(pure/D,7),"mix",round(mix,7),
          "dual",round(upper/(sum(W)*D),7),"support",len(set(draws)))
    return mix-pure/D


def trial():
    # Six one-bit registers shared across source pairs, three tag bits.
    # Rows 0..2 expose the exact singleton, rows 3..5 permit slow deletions.
    rows = [1,2,4,3,6,4]
    def pick(t,i):
        return 2*i+((rows[i]&t).bit_count()&1)

    def scan(circuit):
        # A slot accepts exactly its prescribed bit or is negative (-1).
        return {x for x in range(512) if all(
            circuit[pick(x&7,i)]==((x>>(i+3))&1) for i in range(6))}

    n=nonzero=changes=0
    sizes = set()
    for marks in ([{2*i+(1-(t>>i&1)) for i in range(3)} for t in range(8)]+
                  [{2*i+b for i,b in enumerate(v,3)}
                   for h in range(1,4) for v in product(range(2),repeat=h)]):
        for seed in range(16):
            yes = [(s+1+((seed>>(s%4))&1))%2 for s in range(12)]
            known = {j:t for j,t in enumerate(yes) if j not in marks}
            # Precomputed advice uses no value at a marked slot.
            region = {t+sum(known[pick(t,i)]<<(i+3) for i in range(6))
                      for t in range(8) if all(pick(t,i) in known for i in range(6))}
            sizes.add(len(region))
            earlier = list(yes)
            for j in sorted(marks):
                visible = set()
                for probe in (-1,0,1):
                    now = earlier.copy()
                    now[j] = probe
                    assert region<=scan(now)
                    # A filter that uses the circuit slot, old bits and public rows.
                    visible.add(sum((x^sum(now)).bit_count()&1 for x in region))
                    n += 1
                changes += len(visible)>1
                nonzero += sum((x>>(3+j//2))&1 for x in region)
                earlier[j] = -1
            assert region==scan(earlier)
    assert changes>0 and nonzero>0
    print("probes",n,"nonzero unused reads",nonzero,
          "changed retained counts",changes,"sizes",sorted(sizes))


if __name__=="__main__":
    trial()
    for force in (0,1):
        for m in (2,3,8,12):
            gain = learn(m,force)
        assert gain>0
