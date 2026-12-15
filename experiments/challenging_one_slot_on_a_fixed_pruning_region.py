"""Fix every map and source except a designated slot. Count all changed words."""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import product


def stats(n):
    return int(n == 1), (F(1, 2**(n-1)) if n else 0)


def prices(n):
    return [sum(F(stats(j)[i], j) for j in range(1,n+1)) for i in (0,1)]


def fixed():
    # Unequal fibers, including collisions, empty buckets and an all-word bucket.
    q = 16
    patterns = ([0]*8, [0]*4+[4]*4, list(range(8)),
                [0,2,0,2,8,10,8,10], [0,6,3,5,5,3,6,0])
    moves = []
    for pattern in patterns:
        assert all(pattern[x^y] == pattern[x]^pattern[y] for x,y in product(range(8),repeat=2))
        moves.append(Counter(sum(1<<j for j,b in enumerate(pattern) if b==r)
                             for r in range(q)))
    results = Counter()
    counts = [0,0,0,0]
    for t in range(256):
        current = Counter({t:1})
        bills = [0,0]
        for step,buckets in enumerate(moves):
            later = Counter()
            for s,c in current.items():
                m = s.bit_count()
                for i,f in enumerate(stats(m)):
                    bills[i] += c*f*F(1,q**(step+1))
                lost = 0
                for z,freq in buckets.items():
                    y = s & ~z
                    k = m-y.bit_count()
                    if m:
                        counts[min(k,2)] += c*freq
                        counts[3] += c*freq*int(y==0)
                    lost += k*freq
                    later[y] += c*freq
                assert lost==m
            current = later
        assert sum(current.values())==q**len(moves)
        for i,bill in enumerate(bills):
            assert bill<=prices(t.bit_count())[i]
            results[i] = max(results[i],bill)
    assert all(counts)
    print("256 sets, no change / single / multiple / emptied",counts,
          "maximal charges",results[0], results[1])


def slots():
    # Two rows, two slots each. Stored slot integer 2*y+b tests [x=b]&y.
    # Each row's inactive witness bit is pinned to zero.
    @lru_cache(None)
    def full(maps,circuit):
        found = {}
        for raw in range(64):
            gates = 0
            ok = True
            for j,s in enumerate(circuit):
                z = int(((raw>>(2+j))&1)==(s&1))
                w = z & (s>>1)
                gates |= (z+2*w)<<(2*j)
                if chosen(maps,raw&3,j//2)==j:
                    ok &= bool(w)
                else:
                    ok &= ((raw>>(2+j))&1)==0
            if ok:
                assert raw&3 not in found
                found[raw&3] = raw,gates
        return found

    def chosen(maps,t,i):
        return 2*i+((maps[i]&t).bit_count()%2)

    def evaluate(raw,circuit):
        # Evaluate separately on the reconstructed physical input.
        return sum((1+(s & 2))<<(2*j) for j,s in enumerate(circuit)
                   if (s&1)==(raw>>(2+j))&1)

    n = changes = empty = 0
    score = [0]*4
    visible = [0]*4
    for maps in product(range(4),repeat=2):
        for yes in product((2,3), repeat=4):
            for h in (1,2):
                for rhs in product(range(2), repeat=h):
                    holes = [2*i+b for i,b in enumerate(rhs)]
                    known = {j:(s&1) for j,s in enumerate(yes) if j not in holes}
                    tags = [t for t in range(4) if all(
                        chosen(maps,t,i)!=j for i,j in enumerate(holes))]
                    raws = {t:t+sum(known[j]<<(2+j) for j in
                            [chosen(maps,t,i) for i in (0,1)]) for t in tags}
                    empty += int(not tags)
                    for step,j in enumerate(holes):
                        for previous in product((0,1),repeat=step):
                            c = list(yes)
                            for k,s in zip(holes,previous):
                                c[k] = s
                            c[j] = None
                            for t in tags:
                                assert (raws[t]>>(2+j))&1==0
                            seen = {}
                            for probe in (0,1,2,3):
                                frozen = tuple(probe if u is None else u for u in c)
                                actual = full(maps,frozen)
                                replay = {t:(x,evaluate(x,frozen)) for t,x in raws.items()}
                                assert replay=={t:actual[t] for t in tags}
                                if probe<2 and step==h-1:
                                    assert replay==actual
                                # Observer may read the circuit and all scratch values.
                                kept = [t for t,(x,w) in replay.items()
                                        if (x^w^sum(frozen)).bit_count()%2]
                                score[probe] += int(len(kept)==1)
                                if min(frozen)<2:
                                    visible[probe] += int(len(kept)==1)
                                seen[probe] = replay
                                n += 1
                            changes += int(seen[1]!=seen[2])
    assert changes>0 and empty>0 and len(set(score))==1 and len(set(visible))>1
    print("frozen trials",n,"empty regions",empty,
          "gate changes",changes,"isolation by source",score,visible)


if __name__=="__main__":
    fixed()
    slots()
