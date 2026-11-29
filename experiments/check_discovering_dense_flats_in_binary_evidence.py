"""Audit the flat found from columns and the cost of a global physical proposal."""

from fractions import Fraction
from itertools import combinations
from math import isqrt
from random import Random

from binary_column_base_packing import LinearBasis, maximum_packing
from dense_flat_in_binary_evidence import dense_flat_at_threshold, discover_dense_flat


def direct_rank(vectors):
    space = {0}
    for value in vectors:
        if value not in space:
            space.update([old ^ value for old in space])
    return len(space).bit_length()-1


def small_flats():
    rng = Random(19111)
    total = 0
    for _ in range(120):
        rank = rng.randint(1, 4)
        vectors = [1 << i for i in range(rank)] + [rng.randrange(1, 1 << rank)
                                                    for _ in range(rng.randrange(5))]
        rng.shuffle(vectors)
        columns = dict(enumerate(vectors))
        subsets = [(set(group),direct_rank(vectors[i] for i in group))
                   for size in range(len(vectors)+1) for group in combinations(columns,size)]
        for threshold in range(1,len(vectors)+2):
            core = dense_flat_at_threshold(columns,rank,threshold)
            d = direct_rank(vectors[i] for i in core)
            assert len(core)-threshold*d == max(len(s)-threshold*h for s,h in subsets)
            assert all(direct_rank([*(vectors[i] for i in core), vectors[j]]) > d
                       for j in columns.keys()-core)
            total += 1
    sparse_names = {2**40: 1, 2**41: 1, 2**42: 1, 41: 2}
    assert dense_flat_at_threshold(sparse_names, 2, 2) == frozenset([2**40, 2**41, 2**42])
    assert discover_dense_flat({},0,0) == frozenset()
    assert discover_dense_flat({1:1, 7:1},1,Fraction(999999,1000000)) == frozenset()
    return total


def ceiling_power(target):
    """Smallest j with 2**j >= target."""
    return (target-1).bit_length()


def satellite_columns(n,q,d,steps):
    # n is prime, so each step gives an edge-disjoint Hamilton cycle.
    assert 0 < d <= n and 0 < steps <= (n-1)//2
    vertex_count = n+q
    raw = []
    for step in range(1,steps+1):
        raw.extend((i,(i+step)%n,True) for i in range(n))
    for j in range(q):
        raw.extend((n+j,(i+3*j)%n,False) for i in range(d))
    rng = Random(111+n)
    rng.shuffle(raw)
    # Apply an invertible linear row change to the reduced incidence matrix.
    labels = [1 << i for i in range(vertex_count-1)]
    for _ in range(5*vertex_count):
        i,j = rng.sample(range(vertex_count-1),2)
        labels[i] ^= labels[j]
    labels.append(0)
    columns = {i:labels[a] ^ labels[b] for i,(a,b,_) in enumerate(raw)}
    assert len(set(columns.values())) == len(columns)
    return columns, frozenset(i for i,(_,_,core) in enumerate(raw) if core)


def sparse_graph_control(n):
    q = isqrt(isqrt(n))
    rank = n-1+q
    d = ceiling_power((q+1)**2)
    threshold = ceiling_power((rank+1)**2)
    steps = threshold+1
    columns, core = satellite_columns(n,q,d,steps)
    assert discover_dense_flat(columns,rank,Fraction(1,2)) == core
    assert len(maximum_packing(columns,rank).bases) == d
    flat_basis = LinearBasis()
    for i in core:
        flat_basis.insert(columns[i],i)
    assert len(flat_basis.pivots) == n-1
    x0, x1 = Fraction(1,2**steps), Fraction(1,2**d)
    high = (1+x0)**(n-1) * (1+x1)**q
    low = (1-x0)**(n-1) * (1-x1)**q
    old_expected_lower = (1+x1)**rank / high
    return len(columns), rank, (n-1,q), (steps,d), low/high, old_expected_lower


if __name__ == "__main__":
    print("exhaustive-subset certificates for discovered matrix flats",small_flats())
    for size in (43,67,127):
        k,r,dims,bases,accept,old_price = sparse_graph_control(size)
        assert old_price > 8 and accept > Fraction(2,5)
        print("path positions, rank, layer ranks and bases, new acceptance floor, old attempts floor",
              k,r,dims,bases,float(accept),float(old_price),flush=True)
