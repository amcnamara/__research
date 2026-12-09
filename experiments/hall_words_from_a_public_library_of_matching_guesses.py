"""One paid row decoder for a public list of blind, independently saturated matchings."""

from check_residue_and_shared_inverters_on_clique_permissions import layer_flags
from graphic_nullity_gates_for_bipartite_matching_witnesses import GateList, invert_sort, sorted_counts
from naming_hall_cliques_on_positive_cross_permissions import before
from naming_hall_cuts_with_one_unmatched_pair import CutProgram, installed_nonreach, opposite_marks


def library_cut(n, guesses):
    """All original positive cells remain inputs. A guess contains n−1 disjoint pairs."""
    guesses = tuple(tuple(pairs) for pairs in guesses)
    if n < 1 or not guesses:
        raise ValueError('expected positive side and a nonempty public list')
    cells = tuple(range(n*n))
    c = GateList(len(cells))
    marked = [c.zero]*n
    decision = c.zero
    for pairs in guesses:
        rejected_path, unseen = installed_nonreach(c, n, pairs, cells)
        decision = c.either(decision, rejected_path)
        for (row, _), outside in zip(pairs, unseen, strict=True):
            marked[row] = c.either(marked[row], c.both(rejected_path, outside))

    # Each informative saturation contributes a maximum-deficiency row set on
    # the rank-(n−1) promise. The surviving rows are their common intersection.
    inside = opposite_marks(c, marked, n)
    columns = [c.fold(8, (c.either(marked[i], n*i+j) for i in range(n)), 1)
               for j in range(n)]
    yes = [c.both(decision, w) for w in inside+columns]
    vertices = []
    for i, w in enumerate(yes):
        counts, _ = sorted_counts(c, yes[:i]+yes[i+1:])
        vertices.append((w, counts[n+1]))
    return CutProgram(c, cells, decision, tuple(vertices))


def first_covering_cut(n, guesses):
    """Choose the first informative guess, at any rank, with one nL-level decoder."""
    guesses = tuple(tuple(pairs) for pairs in guesses)
    if n < 1 or not guesses:
        raise ValueError('expected positive side and a nonempty public list')
    cells = tuple(range(n*n))
    c = GateList(len(cells))
    sources = []
    later = c.zero
    # The first informative guess in the supplied order dominates every later one.
    for pairs in guesses:
        active, marks = installed_nonreach(c, n, pairs, cells)
        counts, tape = sorted_counts(c,marks)
        thresholds = [c.either(later,c.both(active,t)) for t in counts[:n]]
        sources.append((pairs,active,marks,tape,thresholds))
        later = c.either(later,active)
    events = [t for *_,group in reversed(sources) for t in group]
    events[0] = c.one
    flags = layer_flags(c,events,list(range(len(events))))
    output = [(c.zero,c.zero)]*(2*n)
    for k,(pairs,active,marks,tape,_) in enumerate(reversed(sources)):
        group = flags[k*n:(k+1)*n]
        phase = c.both(active,c.fold(14,group,0))
        opposites = invert_sort(c,tape,before(c,group)[1:n])
        local = [(c.one,c.zero)]*(2*n)
        for (i,j),marked,reached in zip(pairs,marks,opposites,strict=True):
            local[i], local[n+j] = (reached,marked), (marked,reached)
        for i,(positive,negative) in enumerate(local):
            yes,no = output[i]
            output[i] = c.either(yes,c.both(phase,positive)), c.either(no,c.both(phase,negative))
    return CutProgram(c,cells,later,tuple(output))
