"""Recover a color certificate or prove infeasibility on an explicit family.

False public predictions are not issued outside the family. A failed
recognition raises Outside. A completed negative decision returns None.
"""
from collections import defaultdict
import networkx as nx

from matching_tips_across_different_coupled_cubic_ring_orders import corrected
from recovering_a_coupled_flow_through_petersen_six_terminals import (
    Transfer, cubic, edge, valid)


class Outside(ValueError):
    pass


def columns(g):
    """Binary cycle-space columns. Equal nonzero columns identify two-cuts."""
    out = {edge(*e):0 for e in g.edges}
    for j,c in enumerate(nx.cycle_basis(g)):
        for x,y in zip(c,c[1:]+c[:1]):
            out[edge(x,y)] |= 1<<j
    return out


def all_colorings(g):
    """Each of two binary circulations is given by its basis coefficients."""
    cols = columns(g)
    rank = g.number_of_edges()-len(g)+1
    for i in range(1<<rank):
        a = {e:(i&row).bit_count()%2 for e,row in cols.items()}
        if sum(a.values())!=len(g):
            continue
        for j in range(1<<rank):
            t = {e:a[e]+2*((j&row).bit_count()%2) for e,row in cols.items()}
            if 0 not in t.values():
                assert valid(g,t)
                yield t


def bridge_two_parts(g,cut):
    h = g.copy()
    h.remove_edges_from(cut)
    pieces = []
    for part in nx.connected_components(h):
        a,b = (next(x for x in e if x in part) for e in cut)
        if a==b or g.has_edge(a,b):
            raise Outside("unsupported cap")
        p = h.subgraph(part).copy()
        p.add_edge(a,b)
        pieces.append((p,edge(a,b)))
    (x,i),(y,j) = pieces
    left = decide(x)
    if left is None:
        return None
    right = decide(y)
    if right is None:
        return None
    c,d = left.pop(i),right.pop(j)
    left.update({e:{c:d,d:c}.get(t,t) for e,t in right.items()})
    left.update(dict.fromkeys(cut,c))
    assert valid(g,left)
    return left


def decide(g):
    if not cubic(g):
        raise Outside("simple connected cubic graph expected")
    if len(g)<=16:
        return next(all_colorings(g),None)
    t = corrected(g)
    if t is not None:
        return t
    try:
        reverse = Transfer(g)
    except ValueError:
        reverse = None
    if reverse is not None:
        old = decide(reverse.base)
        return None if old is None else reverse.lift(old)
    cuts = defaultdict(list)
    for e,c in columns(g).items():
        cuts[c].append(e)
    if 0 in cuts:
        return None
    for cut in cuts.values():
        if len(cut)==2:
            return bridge_two_parts(g,cut)
    raise Outside("no certificate from these rules")


class Marker:
    """The receiver 88942d71 supplies an aligned graph, restoration and local unit."""
    def __init__(self,guard):
        self.guard = guard
        self.colors = decide(guard.graph)
        if self.colors is not None:
            assert valid(guard.graph,self.colors)
        self.unit = guard.unit

    def floor_bit(self,rng):
        """Exact activation indicator in expected polynomial time on recognized inputs."""
        if self.colors is None:
            return 0
        if rng.randrange(1+self.unit):
            return 1
        n = sum(1 for _ in all_colorings(self.guard.graph))
        assert n>=1
        return int(rng.randrange(1+self.unit*n)>=1+self.unit)

    def exact_xor(self,rec,rng):
        """rec must have the positive cold reference of the numbered prism model."""
        from reading_the_guarded_split_twice_at_the_numbered_prism_marker import exact_pair
        g = self.guard.guard
        if g is None or tuple(rec.triples)!=g.triples or (rec.marker,rec.inverted)!=(g.marker,g.inverted):
            raise ValueError("different measured input")
        return exact_pair(self.floor_bit,rec,rng)

    def witness(self):
        return self.guard.selection(None if self.colors is None else
                                    tuple(self.colors[e] for e in self.guard.edges))


def read(rec):
    from coupled_flows_from_the_numbered_prism_marker import CoupledGuard
    return Marker(CoupledGuard(rec))
