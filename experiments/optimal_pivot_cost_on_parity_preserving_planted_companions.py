"""Compare optimal pivot loss on planted row signs with complementary exterior words on the original."""

from collections import Counter,defaultdict
from fractions import Fraction
from functools import lru_cache
from math import comb

import networkx as nx

from gaussian_witnesses_on_signed_ordinary_triples import loss
from small_components_of_the_balanced_exterior import ExteriorComponents
from whole_component_pivot_laws import phase


@lru_cache(None)
def fair_minimum(left,right):
    """Exact minimum of two independent fair-binomial counts, averaged over their trials."""
    numerator = sum(min(i,j)*comb(left,i)*comb(right,j)
                    for i in range(left+1) for j in range(right+1))
    return Fraction(numerator,1 << (left+right))


def optimal_means(rows,exterior,half=15,*,retained=None,units=None):
    model = ExteriorComponents(rows,half)
    owner = units if units is not None else {v:c for c,sites in model.sites.items() for v in sites}
    groups = defaultdict(lambda:defaultdict(list))
    for j,(p,a,b) in enumerate(model.rows):
        if retained is not None and j not in retained:
            continue
        if owner[abs(a)] != owner[abs(b)]:
            raise ValueError("the retained row crosses two specified flip units")
        first = exterior[abs(a)] ^ int(a < 0)
        second = exterior[abs(b)] ^ int(b < 0)
        if first == second:
            groups[abs(p)][owner[abs(a)]].append((int(p < 0),first))
    planted,old,repeats = Fraction(0),Fraction(0),0
    for at_pivot in groups.values():
        signs = Counter(sign for group in at_pivot.values() for sign,_ in group)
        planted += fair_minimum(signs[0],signs[1])
        # Sum of the two bank counts has mean equal to half the eligible count.
        # Only their difference needs a distribution for the ordinary optimized cost.
        counts = Counter({0:1})
        for contacts in at_pivot.values():
            repeats += len(contacts)-1
            if len(contacts) == 1:
                targets = (0,1 if contacts[0][0] == 0 else -1)
            else:
                targets = tuple(sum((1 if sign == 0 else -1) for sign,first in contacts if first == flip)
                                for flip in (0,1))
            nxt = Counter()
            for d,n in counts.items():
                for shift in targets:
                    nxt[d+shift] += n
            counts = nxt
        absolute_mean = Fraction(sum(abs(i)*n for i,n in counts.items()),sum(counts.values()))
        old += (Fraction(sum(signs.values()),2)-absolute_mean)/2
    if 4*abs(planted-old) > repeats:
        raise ArithmeticError("the measured change exceeded the repeat-contact bound")
    return planted,old,repeats


def cycle_pieces(rows,half=15):
    model = ExteriorComponents(rows,half)
    exterior = nx.MultiGraph()
    for i,(_,a,b) in enumerate(model.rows):
        exterior.add_edge(abs(a),abs(b),key=i)
    bridges = {frozenset(e) for e in nx.bridges(exterior)}
    retained = {i for i,(_,a,b) in enumerate(model.rows) if frozenset((abs(a),abs(b))) not in bridges}
    graph = nx.Graph()
    graph.add_edges_from((abs(model.rows[i][1]),abs(model.rows[i][2])) for i in retained)
    pieces = [tuple(sorted(c)) for c in nx.connected_components(graph)]
    return retained,pieces


def extend_across_bridges(rows,pivots,fixed,half=15):
    """With all cyclic sites pinned, pay at most one incoming bridge for each nonroot cyclic piece."""
    model = ExteriorComponents(rows,half)
    core,pieces = cycle_pieces(model.rows,half)
    if any(pivots.get(p) not in (0,1) for p in model.pivots):
        raise ValueError("every named pivot must be fixed")
    piece_of = {v:('cycle',i) for i,vs in enumerate(pieces) for v in vs}
    if any(fixed.get(v) not in (0,1) for v in piece_of):
        raise ValueError("every cyclic exterior site must have a value")
    word = dict(pivots)|{v:fixed[v] for v in piece_of}
    forest = nx.Graph()
    for sites in model.sites.values():
        for v in sites:
            piece_of.setdefault(v,('site',v))
            forest.add_node(piece_of[v])
    for j,(p,a,b) in enumerate(model.rows):
        if j not in core:
            forest.add_edge(piece_of[abs(a)],piece_of[abs(b)],row=j)
    if not nx.is_forest(forest):
        raise ArithmeticError("contracting the nonbridge pieces failed to produce a forest")
    allowance = 0
    for tree in nx.connected_components(forest):
        cyclic = [v for v in tree if v[0] == 'cycle']
        root = cyclic[0] if cyclic else min(tree)
        allowance += max(0,len(cyclic)-1)
        if root[0] == 'site':
            word[root[1]] = 0
        for parent,child in nx.bfs_edges(forest,root):
            if child[0] == 'cycle':
                continue
            j = forest[parent][child]['row']
            p,a,b = model.rows[j]
            v = child[1]
            other = abs(a) if abs(b) == v else abs(b)
            word[v] = phase((p,a,b)) ^ word[abs(p)] ^ word[other]
    extra = loss([row for j,row in enumerate(model.rows) if j not in core],word)
    if extra > allowance:
        raise ArithmeticError("too many bridge clauses failed after the named extension")
    return word,extra,allowance
