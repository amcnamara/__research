"""Read small two-edge cuts on the ordinary frame, solve outside, and score a named word."""

from collections import defaultdict,deque
from itertools import combinations

from exterior_pair_waves_before_pivot_repair import role_rows
from gaussian_witnesses_on_signed_ordinary_triples import loss
from graphic_row_syndromes_on_signed_pivot_clauses import word_with_parities
from high_girth_tables_for_balanced_pivot_sources import optimal_word
from interpolating_a_basis_of_the_original_pivot_parities import form_basis,odd_target
from recovering_signed_five_row_paths import recover_printed_junctions
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word


def two_edge_cuts(edges):
    """Enumerate all disconnecting pairs on a connected bridgeless simple graph."""
    adj = defaultdict(list)
    for i,(v,w) in enumerate(edges):
        adj[v].append((w,i))
        adj[w].append((v,i))
    root = next(iter(adj))
    parent = {root:None}
    order = [root]
    tree = set()
    for v in order:
        for w,i in adj[v]:
            if w not in parent:
                parent[w] = (v,i)
                tree.add(i)
                order.append(w)
    if len(order)!=len(adj):
        raise ValueError("expected a connected star and exterior graph")
    signatures = [0]*len(edges)
    pending = dict.fromkeys(order,0)
    for j,i in enumerate(i for i in range(len(edges)) if i not in tree):
        mask = 1<<j
        signatures[i] = mask
        v,w = edges[i]
        pending[v] ^= mask
        pending[w] ^= mask
    for w in reversed(order[1:]):
        v,i = parent[w]
        signatures[i] = pending[w]
        pending[v] ^= pending[w]
    if 0 in signatures:
        raise ValueError("expected a graph without bridges")
    groups = defaultdict(list)
    for i,sig in enumerate(signatures):
        groups[sig].append(i)
    for group in groups.values():
        for a,b in combinations(group,2):
            search = deque([edges[a][0]])
            side = set(search)
            while search:
                v = search.popleft()
                for w,i in adj[v]:
                    if i!=a and i!=b and w not in side:
                        search.append(w)
                        side.add(w)
            yield (a,b),side


def first_punctured_word(grouped,candidates):
    """Solve the odd equations outside each proposed set of erased pivot stars."""
    ordered = tuple(row for star in grouped.values() for row in star)
    names,masks,_,_ = form_basis(ordered)
    labels = tuple(map(odd_target,ordered))
    owners = [abs(row[0]) for row in ordered]
    tried = set()
    for erased in candidates:
        if 16*len(erased)>=3*len(grouped) or erased in tried:
            continue
        tried.add(erased)
        kept = [i for i,v in enumerate(owners) if v not in erased]
        try:
            raw = word_with_parities(names,[masks[i] for i in kept],[labels[i] for i in kept])
        except ArithmeticError:
            continue
        raw = optimal_word(ordered,raw)
        missed = loss(ordered,raw)
        if 32*missed<3*len(ordered):
            return raw,erased,missed
    return None


def construct(rows):
    """Return (named raw word, erased pivots, loss) on a successful deletion, else None."""
    grouped = role_rows(rows)
    def candidates():
        yield frozenset()
        edges = [(v,abs(x)) for v,star in grouped.items() for row in star for x in row[1:]]
        pivots = set(grouped)
        for _,side in two_edge_cuts(edges):
            one = frozenset(pivots.intersection(side))
            yield one
            yield frozenset(pivots-one)
    return first_punctured_word(grouped,candidates())

def construct_printed(printed):
    """Use the received bare or decorated signed clauses alone."""
    source,decorated,mapping = recover_printed_junctions(printed)
    answer = construct(source)
    if answer is None:
        return None
    raw,erased,missed = answer
    return _physical_word(printed,source,decorated,mapping,raw,missed),len(erased),missed
