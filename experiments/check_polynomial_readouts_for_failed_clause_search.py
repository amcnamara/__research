"""Exact field readout partitions, error supports, grouped arithmetic queries, and Fourier readouts."""

from collections import Counter, defaultdict
from functools import lru_cache
from itertools import product
from math import ceil, log2
from random import Random

from check_sat_loss_at_five_row_junctions import print_native
from polynomial_readouts_for_failed_clause_search import (
    batched_choice, degree_of, false_corner, first_failure_queries, query_partitions,
)


def passes(row, word):
    return any((word>>(abs(v)-1)&1) == (v>0) for v in row)


def leaf_tests(stats):
    n = 6
    rows = [(1,-2,3),(-2,4,-5),(4,5,-6),(-1,-3,-6)]
    rng = Random(64125)
    for p, d in product((2,3,5),(1,2,3)):
        for trial in range(24):
            leaves = [list(range(1<<n))]
            for depth in range(1+trial%3):
                next_leaves = []
                for leaf in leaves:
                    terms = [(s,rng.randrange(p)) for s in range(1,1<<n) if s.bit_count() <= d]
                    cells = defaultdict(list)
                    for x in leaf:
                        cells[sum(c for s,c in terms if x & s == s) % p].append(x)
                    next_leaves.extend(cells.values())
                leaves = next_leaves
            tiled = [0]*(1<<n)
            for leaf in leaves:
                chosen = set(leaf)
                indicator = [int(x in chosen) for x in range(1<<n)]
                b = degree_of(indicator,p)
                assert b <= (1+trial%3)*(p-1)*d
                tiled = [a+v for a,v in zip(tiled,indicator)]
                for row in rows:
                    error = [indicator[x]*passes(row,x) for x in range(1<<n)]
                    if any(error):
                        lit = next(v for v in row if any((x>>(abs(v)-1)&1)==(v>0) for x in leaf))
                        part = [indicator[x]*int((x>>(abs(lit)-1)&1)==(lit>0)) for x in range(1<<n)]
                        assert sum(part)>0 and sum(part)*(1<<(b+1)) >= 1<<n
                        assert degree_of(part,p) <= b+1 and all(v<=e for v,e in zip(part,error))
                        stats["imperfect-leaf literal certificates"] += 1
                    else:
                        # Freeze the corner; its residual coefficient function ignores those raw sites.
                        mask = sum(1<<(abs(v)-1) for v in row)
                        fixed = sum(1<<(-v-1) for v in row if v<0)
                        residual = [indicator[(x & ~mask)|fixed] for x in range(1<<n)]
                        assert all(indicator[x] == residual[x]*false_corner(row,x,p) for x in range(1<<n))
                        assert degree_of(residual,p)+len(row) == b
                        stats["truthful-corner PC products"] += 1
            assert tiled == [1]*(1<<n)

    for t in range(1,11):
        n = t+1
        # At the all-zero prefix the last bit remains unknown and the algorithm chooses zero.
        err = [int(x == 1<<t) for x in range(1<<n)]
        last_leaf = [int((x & ((1<<t)-1)) == 0) for x in range(1<<n)]
        for p in (2,3):
            assert degree_of(last_leaf,p) == t and degree_of(err,p) == t+1
            assert sum(err) == 1
            stats["sharp rare-terminal error floors"] += 1


def exact_partitions(stats):
    for p,r in ((2,1),(2,2),(3,1),(3,2)):
        menus = query_partitions(3,p,r)
        @lru_cache(None)
        def optimum(cell,t):
            if not t:
                return int(bool(cell))
            return max(sum(optimum(cell & group,t-1) for group in choice if cell & group)
                       for choice in menus)
        curve = [optimum(255,t) for t in range(4)]
        assert curve == ([1,2,4,8] if p==2 else [1,3,8,8])
        stats["complete one-symbol field partitions"] += len(menus)
    for x in range(8):
        u = x.bit_count()%3
        v = (x&1) if not u else ((x&1)+2*((x>>1)&1))%3
        candidates = [y for y in range(8) if y.bit_count()%3==u and
                      ((y&1) if not u else ((y&1)+2*((y>>1)&1))%3)==v]
        assert candidates == [x]
        stats["explicit ternary two-round decodes"] += 1


def actual_groups(stats):
    rng = Random(32119)
    raw = [tuple(-j if pattern>>i&1 else j for i,j in enumerate((1,2,3))) for pattern in range(8)]
    for p in (2,3,5):
        for count in range(1,9):
            order = rng.sample(range(8),count)
            tables = [first_failure_queries(raw,order,x,p) for x in range(8)]
            for digit in range(1+(count-1).bit_length()):
                column = [([v]+b)[digit] for v,b in tables]
                assert degree_of(column,p) <= 3*count
                stats["group-index polynomial coefficient tables"] += 1
    for mode in ("raw","bare","decorated"):
        if mode == "raw":
            n, clauses = 3, raw
        else:
            _, n, blocks = print_native(raw,mode=="decorated")
            clauses = [c for group in blocks for c in group]
        for trial,d,k,p in product(range(7),(1,2,3,6,13,63,195),(1,2,4),(2,3,5)):
            word = rng.getrandbits(n)
            count = len(clauses) if trial%2 else 1+rng.randrange(len(clauses))
            choices = rng.sample(range(len(clauses)),count)
            actual,rounds = batched_choice(clauses,choices,word,p,d,k)
            expected = next((i for i in choices if not passes(clauses[i],word)),None)
            assert actual == expected
            if d>=3:
                block = min(count,d//3)
                assert rounds <= ceil(count/(k*block))+ceil((block-1).bit_length()/k)
            else:
                assert rounds <= ceil(3*count/k)
            stats["numbered clauses in actual grouped queries"] += count
            stats["complete ordered-sample outputs"] += 1


def phase_symbols(stats):
    for p,k in ((2,4),(3,2),(5,2)):
        symbols = list(product(range(p),repeat=k))
        for y,z in product(symbols,repeat=2):
            phases = Counter(sum(a*(b-c) for a,b,c in zip(s,y,z))%p for s in symbols)
            if y == z:
                assert phases == {0:p**k}
            else:
                assert all(phases[j] == p**(k-1) for j in range(p))
            stats["exact finite-field Fourier measurements"] += len(symbols)


def original_budgets(stats):
    for n,d,k,h in product((128,4096,1<<20),(1,2,3,16,200,8192),(1,3,24,511),(2,19,101,8011,1<<19)):
        h = min(h,n)
        lower = 1+h/(k*d)+log2(h+1)/k
        if d<3:
            upper = ceil(3*h/k)
        else:
            b = min(h,d//3)
            upper = ceil(h/(k*b))+ceil((b-1).bit_length()/k)
        assert upper <= 6*lower
        stats["degree and output-alphabet budgets"] += 1


def main():
    stats = Counter()
    for test in (leaf_tests,exact_partitions,actual_groups,phase_symbols,original_budgets):
        test(stats)
    for k,v in stats.items():
        print(v,k)


if __name__ == "__main__":
    main()
