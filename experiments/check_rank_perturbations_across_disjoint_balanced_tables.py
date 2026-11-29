"""Exhaustive labelled code tests for the direct-sum price of binary rank perturbations."""

from functools import cache
from itertools import product

from singer_sat_interfaces import echelon,kernel
from check_regular_matroids_in_one_balanced_clone_table import span


@cache
def spaces(width):
    """Every binary subspace on the few named coordinates in the exhaustive test."""
    zero = frozenset([0])
    seen = {zero}
    pending = [zero]
    while pending:
        current = pending.pop()
        for v in range(1,1 << width):
            if v in current:
                continue
            extended = current.union(x^v for x in current)
            if extended not in seen:
                seen.add(extended)
                pending.append(extended)
    return tuple(seen)


def dimension(space):
    return len(space).bit_length()-1


def defects(a,b):
    common = dimension(a & b)
    return dimension(a)-common,dimension(b)-common


def direct(a,b,width):
    return frozenset(x | y << width for x in a for y in b)


def flag_images(code,cut,reverse):
    mask = (1 << cut)-1
    if reverse:
        return (frozenset(v & mask for v in code if not v >> cut),
                frozenset(v >> cut for v in code))
    return (frozenset(v & mask for v in code),
            frozenset(v >> cut for v in code if not v & mask))


def flags():
    count = strict = 0
    for approx in spaces(5):
        for reverse in (False,True):
            left,right = flag_images(approx,2,reverse)
            assert dimension(left)+dimension(right)==dimension(approx)
            for a,b in product(spaces(2),spaces(3)):
                total = defects(direct(a,b,2),approx)
                local = tuple(x+y for x,y in zip(defects(a,left),defects(b,right)))
                assert all(x<=y for x,y in zip(local,total))
                strict += local!=total
                count += 1
    return count,strict


def partition_code(code,width):
    """A partition matroid with arbitrary loops has independent distinct nonzero columns."""
    column_patterns = {tuple(v >> i & 1 for v in code) for i in range(width)}
    return sum(any(p) for p in column_patterns)==dimension(code)


def frontier(points):
    return {(a,b) for a,b in points if not any((x<a or y<b) and x<=a and y<=b for x,y in points)}


def direct_optima():
    models = [c for c in spaces(6) if partition_code(c,6)]
    local = [c for c in spaces(3) if partition_code(c,3)]
    count = 0
    for a,b in product(spaces(3),repeat=2):
        printed = direct(a,b,3)
        actual = frontier({defects(printed,c) for c in models})
        left = frontier({defects(a,m) for m in local})
        right = frontier({defects(b,m) for m in local})
        predicted = frontier({(u+x,v+y) for u,v in left for x,y in right})
        assert predicted==actual
        count += 1
    return count,len(models),len(spaces(6))


def defect_ranks(a,b):
    joined = len(echelon([*a,*b]))
    return joined-len(echelon(b)),joined-len(echelon(a))


def graph_rows(edges):
    return [sum(1 << e for e,(u,v) in enumerate(edges) if u!=v and w in (u,v))
            for w in sorted({v for edge in edges for v in edge})]


def fano_pair():
    old = [sum(1 << (v-1) for v in range(1,8) if v >> i & 1) for i in range(3)]
    zero_at_last = [old[0]^old[2],old[1]^old[2]]
    contracted_edges = [(0,1),(0,2),(1,2),(1,2),(0,2),(0,1),(0,0)]
    lifted_edges = [(0,1),(0,2),(1,2),(0,3),(1,3),(2,3),(0,4)]
    assert span(zero_at_last)==span(graph_rows(contracted_edges))
    assert span([*old,1 << 6])==span(graph_rows(lifted_edges))
    assert defect_ranks(old,zero_at_last)==(1,0)
    assert defect_ranks(old,[*old,1 << 6])==(0,1)
    labelled = 0
    for mask in range(128):
        for a,graph in ((zero_at_last,contracted_edges),([*old,1 << 6],lifted_edges)):
            assert len(echelon(x & mask for x in a))==len(echelon(x & mask for x in graph_rows(graph)))
            labelled += 1
    trials = []
    for blocks in range(1,17):
        rows,candidate = [],[]
        for j in range(blocks):
            offset = 7*j
            current = [v << offset for v in [*zero_at_last,old[2]]]
            rows.extend(current)
            candidate.extend(current)
            if j%2==0:
                candidate[-1] = (1 << (offset+13)) if j+1<blocks else 0
        t = (blocks+1)//2
        assert len(echelon(x^y for x,y in zip(rows,candidate)))==t
        assert defect_ranks(rows,candidate)==(t,blocks//2)
        assert defect_ranks(kernel(rows,7*blocks),kernel(candidate,7*blocks))==(blocks//2,t)
        trials.append(t)
    return labelled,len(trials),trials[-1]


if __name__=="__main__":
    print("all two-block flags and strict improvements",flags())
    print("Pareto frontiers, partition models and candidate spaces",direct_optima())
    print("labelled graph ranks, Fano sums and final exact cost",fano_pair())
