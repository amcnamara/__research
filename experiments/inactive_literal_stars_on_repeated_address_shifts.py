"""Check finite factors and a fixed pin for the linear old support bound."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations,product
from math import comb
from random import Random


def pin(seed=1):
    rng = Random(seed)
    cs = []
    for i,j in combinations(range(1,64),2):
        k = i^j
        if k>j:
            forbidden = rng.randrange(1,8)
            cs.append(tuple(-x if forbidden>>r & 1 else x for r,x in enumerate((i,j,k))))
    return cs


def pin_census(seed):
    # Finite check on this fixed complete triple system. Close any
    # single unassigned literal when both other literals are false.
    cs = pin(seed)
    assert len(cs)==651
    pairs = Counter(tuple(sorted((abs(i),abs(j)))) for c in cs for i,j in combinations(c,2))
    assert len(pairs)==comb(63,2) and set(pairs.values())=={1}
    assert all(any(i<0 for i in c) for c in cs)
    bound = sum(comb(63,s)*F(6,7)**max(31*s-s*(s-1)//2,(31*s+2)//3)
                for s in range(1,64))
    assert bound<1
    leaves = 0
    outputs = []
    def test(lits):
        nonlocal leaves
        while len(lits)<63:
            for c in cs:
                a = [i for i in c if -i not in lits]
                if not a:
                    leaves += 1
                    return
                if len(a)==1 and a[0] not in lits:
                    lits.add(a[0])
                    break
            else:
                bit = next(i for i in range(1,64) if i not in lits and -i not in lits)
                test(lits|{bit})
                test(lits|{-bit})
                return
        leaves += 1
        if all(lits.intersection(c) for c in cs):
            outputs.append(lits)
    test(set())
    print('pin',seed,float(bound),leaves,len(outputs), flush=True)
    assert set(range(-63,0)) in outputs
    assert len(outputs)==(2 if seed==0 else 1)


def expansion():
    # Four bits pinned at zero, last one appearing once.
    base = [(a,b,c) for a,b,c in product((1,-1),(2,-2),(3,-3))
            if (a,b,c)!=(1,2,3)] + [(1,2,-4)]
    aliases = {}
    nextname = 0
    cycles = []
    for x in range(1,5):
        uses = [(j,i) for j,c in enumerate(base) for i,k in enumerate(c) if abs(k)==x]
        slots = len(uses)+8
        cycle = [(nextname+i+1)*(-1 if i%2 else 1) for i in range(slots)]
        nextname += slots
        for (j,i),a in zip(uses,cycle[8:]):
            aliases[j,i] = a if base[j][i]>0 else -a
        cycles.append(cycle)
    # First four positive and four negative copies are all degree two.
    edge = [tuple(aliases[j,i] for i in range(3)) for j in range(len(base))]
    for cycle in cycles:
        for i,a in enumerate(cycle):
            unit = nextname+1
            edge.append((-a,cycle[(i+1)%len(cycle)],unit))
            edge.extend(tuple((abs(x)+nextname)*(1 if x>0 else -1) for x in c) for c in pin())
            nextname += 63
    count = Counter(abs(i) for c in edge for i in c)
    pairs = Counter(tuple(sorted((abs(i),abs(j)))) for c in edge for i,j in combinations(c,2))
    assert set(pairs.values())=={1} and min(count.values())==2 and max(count.values())==32
    print('roles',len(count),len(edge),Counter(count.values()))
    assert all(count[abs(a)]==2 for c in cycles for a in c[:8])


def local(d):
    # Zero is the prescribed inactive-neighbor forbidden pair after signing.
    m = 1<<(2*d)
    shift = [x for x in range(m) if all((x>>(2*i)) & 3 for i in range(d))]
    assert len(shift)==3**d
    table = Counter(x^y for x,y in product(shift,repeat=2))
    for h in range(m):
        touched = sum(bool((h>>(2*i))&3) for i in range(d))
        assert table[h]==3**(d-touched)*2**touched
    for r in (1,2,4,8,32):
        joint = sum((F(t,m)**r for t in table.values()), F())/m
        single = F(3,4)**(r*d)
        assert joint/single == (F(1,4)+F(3,4)*F(2,3)**r)**d
        if r in (2,32):
            print('degree, offsets, union over single', d,r,float(2-joint/single))
    for (a,b,c) in product(range(4),repeat=3):
        # For any forbidden leaf value, bounded below by 1/3.
        def marginal(t):
            return F(sum(x!=t and not (x&1) for x in range(4)),3)
        assert marginal(a)*marginal(b)*marginal(c)>=F(1,27)


if __name__=='__main__':
    pin_census(0)
    pin_census(1)
    expansion()
    for degree in range(2,6):
        local(degree)
