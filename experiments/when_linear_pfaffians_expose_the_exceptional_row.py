"""Compare linear Pfaffian recovery with a graph criterion on all small supports."""

from collections import Counter
from itertools import combinations, product

from separating_one_mixed_quadratic_by_polar_minors import pfaffian
from semilinear_shift_grouping import solver


def criterion(vertices,edges,extra):
    """In four-sets without two disjoint graph edges, test one linear system."""
    columns = dict.fromkeys(edges,0)
    right = 0
    simple = False
    for i,part in enumerate(combinations(vertices,4)):
        block = sum(part)
        present = [e for e in columns if e&block==e]
        if any(block^e in columns for e in present):
            continue
        for e in present:
            if block^e in extra:
                columns[e] |= 1<<i
        # Count each complete pairing in extra just once.
        odd = sum(e&block==e and e<(block^e) and block^e in extra for e in extra)%2
        if odd:
            simple |= not present
            right |= 1<<i
    solve,_ = solver(columns.values())
    return solve(right) is None,simple


def exhaustive(n):
    vertices = [1<<i for i in range(n)]
    pairs = [a|b for a,b in combinations(vertices,2)]
    stats = Counter()
    for status in product(range(3),repeat=len(pairs)):
        edges = [e for e,b in zip(pairs,status) if b==1]
        extra = {e for e,b in zip(pairs,status) if b==2}
        separates,simple = criterion(vertices,edges,extra)
        base = [{e} for e in edges]
        answer = pfaffian(n,base+[extra])
        assert answer==([1<<len(edges)] if separates else [])
        assert not simple or separates
        stats[separates,simple] += 1
    print("n, assignments, linear and independent-set checks",
          n,sum(stats.values()),dict(stats),flush=True)


if __name__=="__main__":
    exhaustive(4)
    exhaustive(5)
