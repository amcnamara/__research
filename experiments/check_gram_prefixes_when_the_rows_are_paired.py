"""Independent endpoint enumeration and full-count trace simulation."""
from itertools import product
from random import Random
from check_the_conflicts_of_paired_demand_rows import Paired
from first_gram_prefix_for_paired_demand_rows import index,search
from shared_integer_from_numbered_cubic_tables import totals


def attained(m,b):
    """b flipped sites. Count positives separately in the two sets."""
    k,n = 15*m,30*m+13
    # For a fixed overall weight w, the extremes come from saturating
    # first one set and then the other. Enumerate all middle assignments.
    values = set()
    for w in range(k,k+14):
        for negative_block in range(max(w-n+b,0),min(w,b)+1):
            values.add(w-2*negative_block+b)
    lo = max(0,k-b,b-(k+13))
    assert values==set(range(lo,n-lo+1))
    hits = sorted(w for w in values if w%15 == 14)
    assert (hits[0]//15 if hits else m)==index(m,b//30)
    return values


def printed():
    """The other two groups alone can accommodate all imposed signs."""
    p = Paired(1,4,reverse=5)
    k = p.size
    assert k+13 == 73
    checks = 0
    for j in range(1,4):
        tested = p.sites[0]+p.sites[j]
        spare = sorted(set(range(p.nsites))-set(tested))
        assert len(tested)==k+13 and len(spare)==k
        # Both endpoints of every signed count on the two groups and
        # every possible ordinary count on the full 73-position support.
        masks = set()
        for root,other in product((0,1),repeat=2):
            masks.add((root,)*43+(other,)*30)
        for ones in range(74):
            masks.add((1,)*ones+(0,)*(73-ones))
        for mask in sorted(masks):
            x = [0]*p.nsites
            for i,b in zip(tested,mask):
                x[i] = b
            for i in spare[:max(0,k-sum(mask))]:
                x[i] = 1
            pos = p.assign(x)
            assert len(set(pos.values())) == len(pos) == 2*k
            for (a,b,c),i in pos.items():
                assert i in p.leaves[a,b,c] and x[i] == b
                assert not b or pos[a,0,c]!=p.shift[i]
            checks += 1
    print('Genuine 73-site extensions',checks,flush=True)


def play(m):
    # Independent row order, site order and complemented representatives.
    rng = Random(41935+m)
    pools = [i for i in range(m) for _ in range(30+13*(i==0))]
    rng.shuffle(pools)
    ids = tuple(rng.sample(range(10**6),len(pools)))
    aliases = tuple(rng.choice((1,-1)) for _ in pools)
    eq = {}
    for q in (3,5):
        rows = []
        for j in range(m):
            row = {(i,):b for i,b,h in zip(ids,aliases,pools) if h==j}
            row[()] = sum(b<0 for b in row.values())+int(j==0)
            rows.append(row)
        rng.shuffle(rows)
        eq[q] = rows
    sets = [attained(m,j*30) for j in range(m)]
    costs = []
    for flips in product((0,1),repeat=m-1):
        expected = tuple(b*(-1 if h and flips[h-1] else 1) for b,h in zip(aliases,pools))
        def test(rows,log):
            signs = rows[3][0]
            assert signs==rows[5][0]
            root = signs[pools.index(0)]==expected[pools.index(0)]
            b = sum((a==v)!=root for a,v in zip(signs,expected))
            assert b%30 == 0
            values = log['values'] = totals(len(signs),rows)
            for w in values:
                log[w] = {}
                if w in sets[b//30]:
                    return True
                log[w]['failure'] = 'outside attained interval'
            return False
        info = {}
        assert not search(eq,ids,test,info)
        assert info['excluded'] in (expected,tuple(-v for v in expected))
        costs.append(info['trials'])
    assert max(costs) <= m+1
    print('Groups, hidden orientations, calls, indices',m,len(costs),max(costs),
          [index(m,j) for j in range(m)],flush=True)


if __name__ == '__main__':
    printed()
    for m in (3,4,7,8):
        play(m)
    for m in range(3,257):
        assert len({index(m,j) for j in range(m)})==m
    print('Every first hit distinguishes the mismatch count through 256 groups')
