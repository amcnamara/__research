"""A two-deficit Hall witness on positive independent cross permissions."""

from itertools import combinations

from check_residue_and_shared_inverters_on_clique_permissions import layer_flags
from graphic_nullity_gates_for_bipartite_matching_witnesses import GateList, invert_sort, sorted_counts
from naming_hall_cliques_on_positive_cross_permissions import before
from naming_hall_cuts_with_one_unmatched_pair import CutProgram


def no_augmenting_path(c, n, wires, free_rows, free_cols, installed):
    """Directed path after contracting the surviving installed matching edges."""
    pairs = len(installed)
    blocked = [c.fold(8, (wires[n*i+j] for i in free_rows), 1) for _,j in installed]
    unseen = [c.one]*pairs
    for _ in range(pairs):
        unseen = [c.both(c.both(unseen[v], blocked[v]),
                         c.fold(8, (c.either(unseen[u], wires[n*i+j])
                                    for u,(i,_) in enumerate(installed) if u != v), 1))
                  for v,(_,j) in enumerate(installed)]
    direct = c.fold(8, (wires[n*i+j] for i in free_rows for j in free_cols), 1)
    last = (c.either(unseen[v], wires[n*i+j]) for v,(i,_) in enumerate(installed) for j in free_cols)
    return c.both(direct,c.fold(8,last,1))


def below_matching_size(c, n, wires, pairs, target, skip=None):
    """Positive predicate for absence of a target matching, optionally omitting a row."""
    installed = tuple((i,j) for i,j in pairs if i != skip)
    needed = target-len(installed)
    if needed <= 0:
        return c.zero
    rows = tuple(i for i in range(n) if i != skip and all(i != r for r,_ in installed))
    cols = tuple(j for j in range(n) if all(j != k for _,k in installed))
    if needed > min(len(rows),len(cols)):
        return c.one
    # A free endpoint costs one vertex, as does interrupting either end of an installed pair.
    nodes = tuple((0,i) for i in rows) + tuple((1,j) for j in cols) + tuple((2,i) for i,_ in installed)
    tests = []
    for cut in combinations(nodes,needed-1):
        src = [i for i in rows if (0,i) not in cut]
        dst = [j for j in cols if (1,j) not in cut]
        alive = [(i,j) for i,j in installed if (2,i) not in cut]
        tests.append(no_augmenting_path(c,n,wires,src,dst,alive))
    return c.fold(14,tests,0)


def two_deficit_cut(n, pairs):
    pairs = tuple(pairs)
    if (n < 2 or len(pairs) != n-2 or len({i for i,_ in pairs}) != n-2
            or len({j for _,j in pairs}) != n-2 or any(min(i,j)<0 or max(i,j)>=n for i,j in pairs)):
        raise ValueError('expected n−2 public disjoint missing pairs')
    fixed = {i*n+j for i,j in pairs}
    cells = tuple(e for e in range(n*n) if e not in fixed)
    c = GateList(len(cells))
    optional = {e:i for i,e in enumerate(cells)}
    wires = [optional.get(e,c.zero) for e in range(n*n)]
    positive = below_matching_size(c,n,wires,pairs,n)
    two = below_matching_size(c,n,wires,pairs,n-1)
    marks = [[below_matching_size(c,n,wires,pairs,n-d,skip=i) for i in range(n)] for d in (1,2)]
    orders = [sorted_counts(c,row) for row in marks]
    first, second = (item[0] for item in orders)
    events = ([c.one] + [c.either(two,first[i]) for i in range(1,n)] + [two]
              + [c.both(two,second[i]) for i in range(1,n-1)])
    assert len(events) == 2*n-1
    flags = layer_flags(c,events,list(range(len(events))))
    parts = (flags[:n],flags[n:])
    choices = [c.both(positive,c.fold(14,parts[0],0)), two]
    output = [c.zero]*(2*n)
    for d,(row, (_,tape), levels, phase) in enumerate(zip(marks,orders,parts,choices),1):
        opposites = before(c,levels)[1:]
        opposites += [opposites[-1]]*(n-len(opposites))
        exposed = invert_sort(c,tape,opposites)
        seen = c.zero
        for i in range(n):
            keep = exposed[i] if d == 1 else c.both(exposed[i], seen)
            output[i] = c.either(output[i],c.both(phase,keep))
            seen = c.either(seen,exposed[i])
        for j in range(n):
            outside = c.fold(8,(c.either(row[i],wires[n*i+j]) for i in range(n)),1)
            output[n+j] = c.either(output[n+j],c.both(phase,outside))
    vertices = []
    for i, selected in enumerate(output):
        thresholds, _ = sorted_counts(c,output[:i]+output[i+1:])
        vertices.append((selected,thresholds[n+1]))
    return CutProgram(c,cells,positive,tuple(vertices))
