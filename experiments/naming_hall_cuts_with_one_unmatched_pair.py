"""Name a Hall cut using positive permissions and one public matching of size n−1."""

from dataclasses import dataclass
from itertools import permutations

from check_residue_and_shared_inverters_on_clique_permissions import layer_flags
from graphic_nullity_gates_for_bipartite_matching_witnesses import GateList, invert_sort, sorted_counts
from naming_hall_cliques_on_positive_cross_permissions import before, native_wires


@dataclass(frozen=True)
class CutProgram:
    circuit: GateList
    cells: tuple
    decision: int
    vertices: tuple


def opposite_marks(c, marks, levels):
    """Restore both signs of all monotone marks from the paid range of their sum."""
    sorted_marks, tape = sorted_counts(c, marks)
    flags = layer_flags(c, sorted_marks, list(range(levels)))
    return invert_sort(c, tape, before(c, flags)[1:1+len(marks)])


def installed_nonreach(c, n, pairs, wires):
    """Positive sink and internal nonreachability rails after installing the given pairs."""
    pairs = tuple(pairs)
    rows = {i for i,_ in pairs}
    cols = {j for _,j in pairs}
    if (n < 1 or len(pairs) != n-1 or len(rows) != n-1 or len(cols) != n-1
            or any(not 0 <= k < n for k in rows | cols)):
        raise ValueError('expected n−1 distinct disjoint installed pairs on the two shores')
    free_row, = set(range(n))-rows
    free_col, = set(range(n))-cols
    row_ids = [free_row, *(i for i,_ in pairs)]
    col_ids = [*(j for _,j in pairs), free_col]
    # The contracted nodes are source 0, then the matched pairs, then sink n.
    unseen = [c.zero] + [c.one]*n
    for _ in range(n):
        following = [c.zero]
        for v, j in enumerate(col_ids, 1):
            previous = (c.either(unseen[u], wires[i*n+j])
                        for u,i in enumerate(row_ids) if u != v)
            following.append(c.both(unseen[v], c.fold(8, previous, 1)))
        unseen = following
    decision = unseen[-1]
    marked = unseen[1:-1]
    return decision, marked


def installed_cut(n, pairs):
    pairs = tuple(pairs)
    fixed = {i*n+j for i,j in pairs}
    cells = tuple(e for e in range(n*n) if e not in fixed)
    wires = {e:i for i,e in enumerate(cells)}
    c = GateList(len(cells))
    decision, marked = installed_nonreach(c, n, pairs, wires)
    reached = opposite_marks(c, marked, n)
    vertices = [(decision,c.zero)]*(2*n)
    for (i,j), no, yes in zip(pairs, marked, reached, strict=True):
        left = (c.both(decision, yes), c.both(decision, no))
        vertices[i], vertices[n+j] = left, left[::-1]
    return CutProgram(c, cells, decision, tuple(vertices))


def unnamed_cut(n):
    """Exponential positive exposure predicates when only the existence of n−1 pairs is known."""
    if n < 1:
        raise ValueError('expected positive shore size')
    c = GateList(n*n)
    unexposed = []
    for skip in range(n):
        rows = [i for i in range(n) if i != skip]
        # Permute all columns, using the last one as the unmatched column.
        blockers = (c.fold(14, (i*n+j for i,j in zip(rows, pi)), 0)
                    for pi in permutations(range(n)))
        unexposed.append(c.fold(8, blockers, 1))
    outside = [c.fold(8, (c.either(unexposed[i], i*n+j) for i in range(n)), 1)
               for j in range(n)]
    decision = c.fold(14, outside, 0)
    exposed = opposite_marks(c, unexposed, n)
    yes = [c.both(decision, w) for w in exposed+outside]
    # On positive inputs the word has n+1 vertices. The other active rail recognizes
    # n+1 selections among the remaining names. Negative inputs have both rails zero.
    vertices = []
    for i, w in enumerate(yes):
        counts, _ = sorted_counts(c, yes[:i]+yes[i+1:])
        vertices.append((w, counts[n+1]))
    return CutProgram(c, tuple(range(n*n)), decision, tuple(vertices))


def zero_gated_native(program, host):
    c = program.circuit
    wires = native_wires(program, host)
    gated = {w: c.both(program.decision, w) for w in set(wires)}
    return [gated[w] for w in wires]
