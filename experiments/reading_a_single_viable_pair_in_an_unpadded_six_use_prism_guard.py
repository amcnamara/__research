"""A certified two-name law on the received unpadded serial six-use image.

The prior inverse takes signed clauses only. No constructor roles, source
assignment, ordering of the route sites or additional padding enter the API.
"""

from fractions import Fraction
from itertools import product

import networkx as nx

from branching_on_components_of_a_received_signed_prism_guard import components
from check_the_two_directed_cycles_of_a_mixed_prism_guard import (
    SignedPaths, narrow, solutions)
from count_the_remaining_pools_of_a_six_use_prism_guard import ActiveFiber
from counting_independent_moves_at_a_guarded_prism_deficit import bounded_coin
from counting_legal_moves_on_two_mixed_prism_constants import minimum_degree_choices
from reading_the_guarded_split_twice_at_the_numbered_prism_marker import exact_pair
from signed_gate_recovery_for_qhorn_prism_markers import SignedGuard, require


def forced(p):
    """Find sites every entrance-to-exit path visits in its own color."""
    fixed = {}
    for b, routes in enumerate(p.routes):
        graph = nx.DiGraph()
        graph.add_edges_from((x,y) for x,tail in routes.items() for y in tail)
        dom = nx.immediate_dominators(graph,p.starts[b])
        x = p.pools[b][0]
        while x != p.starts[b]:
            x = dom[x]
            if fixed.get(x,b) != b:
                return None
            fixed[x] = b
    return fixed


def pin_rails(p):
    bits = (1,0,0,0,1,1,0)
    require(bits in p.prefixes(),"missing active lock")
    pin = dict(zip(p.prefix,bits,strict=True))
    for b,side in enumerate(zip(*p.rails)):
        pin.update(dict.fromkeys(side,b))
    return pin


def pool_cube(p, word):
    """Count and exhibit disjoint safe flips on one actual canonical word."""
    assert narrow(p.rows,word) == []
    out = []
    for b,q in enumerate(p.pools):
        assert all(word[x]==b for x in q)
        graph = {x:set() for x in q[1:] if any(word[y]!=b for y in p.g[1-b][x])}
        count = len(graph)
        for row in p.rows:
            true = [abs(x) for x in row if word[abs(x)]==(x>0)]
            if not any(x not in graph for x in true):
                assert len(true) == 2
                i,j = true
                graph[i].add(j)
                graph[j].add(i)
        assert max(map(len,graph.values()),default=0) <= 4
        kept = minimum_degree_choices(graph)
        assert 5*len(kept)>=count
        out.append((count,kept))
    removed = set(out[0][1])|set(out[1][1])
    assert all(any(abs(x) not in removed and word[abs(x)]==(x>0) for x in c)
               for c in p.rows)
    return tuple(out)


class ShortCore:
    """After mandatory path pins, enumerate each small residual component."""
    def __init__(self,p):
        self.p = p
        self.fixed = forced(p)
        self.tables = []
        self.width = 0
        if self.fixed is None:
            return
        rails = pin_rails(p)
        pools = {v:b for b,side in enumerate(p.pools) for v in side}
        rows = narrow(p.rows,rails|pools|self.fixed)
        if rows is None:
            self.fixed = None
            return
        unused = p.core-self.fixed.keys()
        groups = components(rows)
        for part in groups:
            names = {abs(x) for c in part for x in c}
            require(names <= unused,"noncore residue")
            unused = unused-names
            self.width = max(self.width,len(names))
            require(self.width <= max(26,len(p.names).bit_length()),
                    "large surviving route component")
            table = tuple(solutions(part,names))
            if not table:
                self.fixed = None
                return
            self.tables.append(table)
        self.tables.extend(({x:0},{x:1}) for x in sorted(unused))

    def assignments(self):
        if self.fixed is not None:
            for group in product(*self.tables):
                word = self.fixed.copy()
                for part in group:
                    word.update(part)
                assert set(word) == self.p.core
                yield word


def trial(p, last):
    """Try just the first or last blue continuation at each encountered fork."""
    seen = set()
    v = p.starts[0]
    while v in p.core:
        seen.add(v)
        v = sorted(p.routes[0][v])[-1 if last else 0]
    # Value one wherever the red route can still escape. A blue-only
    # position off the chosen path needs no red route.
    g = nx.DiGraph()
    g.add_edges_from((u,w) for u,tail in p.routes[1].items() for w in tail)
    live = set(p.core)-set(p.routes[1])-seen
    live.add(p.pools[1][0])
    for v in reversed(list(nx.topological_sort(g))):
        if v not in seen and v in p.core and p.routes[1][v] & live:
            live.add(v)
    return {v:int(v in live) for v in p.core}


def canonical(p,core):
    pools = {v:b for b,side in enumerate(p.pools) for v in side}
    return pin_rails(p)|pools|core


def decision_bound(n):
    """Conditional on an active pair existing. No input witness is used."""
    return 2 + (4 << (max(n-53,0)+95)//96)


class CoreOffer:
    """One obtained core suffices for a short coin. Keep exactness separate."""
    def __init__(self,rows,*,first_only=False):
        self.p = p = SignedPaths(rows)
        self.parts = None
        self.word = self.fiber = None
        self.moves = ()
        self.bound = 2
        if first_only:
            for last in (False,True):
                bits = trial(p,last)
                if narrow(p.rows,canonical(p,bits)) == []:
                    break
            else:
                raise ValueError("both single paths failed")
        else:
            self.parts = ShortCore(p)
            bits = next(self.parts.assignments(),None)
        if bits is None:
            # Inconsistent mandatory pins or a proved empty component.
            self.coin = None
            return
        w = self.word = canonical(p,bits)
        require(narrow(p.rows,w)==[],"invalid route completion")
        self.moves = pool_cube(p,w)
        self.fiber = f = ActiveFiber(p,bits)
        k = sum(len(v) for _,v in self.moves)
        assert f.mass >= 4*(1<<k)
        require(len(p.names)<=96*k+53,"outside serial occurrence bound")
        self.bound += f.mass
        assert self.bound>=decision_bound(len(p.names))
        self.coin = bounded_coin(len(p.names),self.bound)

    def floor_coin(self,rng):
        """Use both constants and the separate default, then entire active fibers."""
        if self.parts is None:
            raise ValueError("need core enumeration for the exact option")
        total = 3
        if rng.randrange(total):
            return 1
        for values in self.parts.assignments():
            weight = ActiveFiber(self.p,values).mass
            assert weight > 0
            total += weight
            if rng.randrange(total) < weight:
                return 1
        return 0


class UnpaddedPair:
    """Same signed guard and offsets as before. The two calls have different scope."""
    def __init__(self,rec,*,first_only=False):
        self.rec = rec
        self.g = g = SignedGuard(rec,allow_rail_first=True)
        require(0<rec.law.q<Fraction(1,1<<(rec.law.N+g.n+4)),
                "registered heat required")
        self.offer = CoreOffer(g.clauses,first_only=first_only)

    def short(self,rng):
        if self.offer.coin is None:
            return exact_pair(lambda r: int(r.randrange(3)!=0),self.rec,rng)
        return self.offer.coin.draw(rng)

    def exact(self,rng):
        require(self.offer.parts is not None,"missing enumeration")
        return exact_pair(self.offer.floor_coin,self.rec,rng)

    def refined(self,precision,rng):
        """Joint error at most 2**(-precision). Expected poly(file size,2**precision)."""
        require(precision>=0,"nonnegative precision required")
        coin = self.offer.coin
        if coin is None or coin.error<=Fraction(1,1<<precision):
            return self.short(rng)
        n = self.g.n
        require(n<=96*precision+53,"outside certified small-size range")
        count = sum(all(any(w[abs(x)-1]==(x>0) for x in row) for row in self.g.clauses)
                    for w in product((0,1),repeat=n))
        return exact_pair(lambda r:int(r.randrange(1+count)!=0),self.rec,rng)
