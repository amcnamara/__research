"""Check affine ambiguity, integral vs fractional switches and every assignment."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from random import Random
from types import SimpleNamespace

from check_quotient_planes_from_only_shuffled_forms import change, collision
from check_untyped_partition_demands_after_an_arbitrary_shuffle import observations
from exact_loss_from_the_shuffled_affine_columns import (
    Quotient, loss, loss_tables, residual, solve)


def arrangements():
    """Direct endpoint test of the geometric step, no linear-system solver."""
    choices = [[(x,x^d) for x in range(8) if x<x^d] for d in range(1,8)]
    census = Counter()
    total = 0
    for picked in product(*choices):
        total += 1
        degrees = [0]*8
        tags = [0]*8
        for d,pair in enumerate(picked,1):
            for x in pair:
                degrees[x] += 1
                tags[x] ^= d
        if not all(n%2 for n in degrees) or len(set(tags))!=8:
            continue
        center = tags.index(0)
        drift = [v^tags[0]^x for x,v in enumerate(tags)]
        assert all(drift[a^b]==drift[a]^drift[b] for a,b in combinations(range(8),2))
        rank = len(set(drift)).bit_length()-1
        census[rank] += 1
        if rank<=1:
            assert all((center^drift[d]) in row for d,row in enumerate(picked,1))
        else:
            for e in range(1,8):
                assert any(d!=e and drift[d] not in (0,d,e,d^e) for d in range(1,8))
    assert census=={0:8,1:168,2:336}
    print("tested arrangements",total,"surviving displacement ranks",dict(census))


def packet(rows,seed,dense=False):
    n = max(abs(i) for row in rows for i in row)
    p = SimpleNamespace(n=n,L=2*n+7*len(rows),rows=rows)
    (columns,_,marker),perm = observations(p,seed)
    if dense:
        columns,marker = change(columns,marker,seed+631,True)
    return Quotient(columns,marker),perm[:2*n]


def compare(tables,rows,perm,words):
    total = 0
    for x in words:
        word = {min(perm[2*j],perm[2*j+1]): t^int(perm[2*j]<perm[2*j+1])
                for j,t in enumerate(x)}
        expected = sum(all(x[abs(i)-1]==(i<0) for i in row) for row in rows)
        assert loss(tables,word)==expected
        total += 1
    return total


def cycle(vertices,hub,weights,base):
    rows = []
    assert len(vertices)%2==0
    for i,(a,b,w) in enumerate(zip(vertices,vertices[1:]+vertices[:1],weights,strict=True)):
        t = (-1)**i
        rows += [(t*a,t*b,hub)]*(base+w)
        rows += [(-t*a,-t*b,hub)]*base
    return rows


def trials(rows,expected,seed):
    q,perm = packet(rows,seed,True)
    _,choices,eq = residual(q)
    keys = tuple(choices)
    def valid(values):
        return all(sum(values[s]*v for s,v in r.items())==t for r,t in eq)
    count = sum(valid(dict(zip(keys,x))) for x in product(range(2),repeat=len(keys)))
    assert count==expected
    # Measure rational dependence: check a nonzero homogeneous solution.
    zero = solve([(r,0) for r,_ in eq],keys,free=1)
    assert any(zero.values())
    tests = []
    for u in (0,Fraction(1,2),7):
        values = solve(eq,keys,free=u)
        assert valid(values)
        tests.append(values)
        tables = loss_tables(q,free=u)
        compare(tables,rows,perm,product(range(2),repeat=len(perm)//2))
    print("overlap",len(keys),"integral choices",count,"tested rational choices",
          *(tuple(map(str,x.values())) for x in tests))
    return tests


def check():
    common = [1,2,3,4]
    first = cycle(common,5,[1]*4,0)
    solutions = trials(first,2,3023)
    assert all(v==Fraction(1,2) for v in solutions[1].values())
    weighted = cycle(common,5,[1,2,3,4],3)
    q,_ = packet(weighted,212)
    _,d,eq = residual(q)
    # The unique integral signing can be perturbed by half a unit of flow.
    assert len(d)==4
    v, = [dict(zip(d,x)) for x in product(range(2),repeat=4)
          if all(sum(c*a for c,a in zip((r.get(s,0) for s in d),x))==k for r,k in eq)]
    mix = {s:Fraction(1,2*max(delta)) for s,delta in d.items()}
    mix = {s:(1-x if v[s] else x) for s,x in mix.items()}
    assert all(sum(mix[s]*c for s,c in r.items())==k for r,k in eq)
    assert sorted(min(t,1-t) for t in mix.values())==list(map(lambda d:Fraction(1,2*d),[4,3,2,1]))
    trials(weighted,1,212)
    # The two cycles share one spoke, and signs need not be resolved separately.
    trials(cycle(common,8,[1]*4,0)+cycle([1,5,6,7],8,[1]*4,0),4,6612)
    rng = Random(34005)
    n = 60
    rows = cycle(list(range(1,n+1)),n+1,[1+i%4 for i in range(n)],3)
    q,perm = packet(rows,468)
    stats = {}
    tables = loss_tables(q,stats,free=Fraction(23,5))
    assert stats["switches"]==n
    print("growing weighted comparison",stats,compare(tables,rows,perm,
          (rng.choices(range(2),k=n+1) for _ in range(256))))


def stress():
    rng = Random(4653)
    ntested = 0
    for seed in range(135):
        n = rng.randrange(4,7)
        rows = []
        for ids in combinations(range(1,n+1),3):
            for _ in range(rng.randrange(7)):
                rows.extend([tuple(i*(-1)**rng.getrandbits(1) for i in ids)]*rng.randrange(1,4))
        q,perm = packet(rows,seed+31,True)
        tables = loss_tables(q,free=Fraction(-2,3))
        ntested += compare(tables,rows,perm,product(range(2),repeat=n))
    print("dense reparametrizations",seed+1,"all assignments",ntested)


if __name__=="__main__":
    collision()
    arrangements()
    check()
    stress()
