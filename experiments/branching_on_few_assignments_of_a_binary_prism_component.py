"""Recover one affordable binary component before a signed guard's two-sign forest."""
from collections import Counter
from types import SimpleNamespace

from branching_on_components_of_a_received_signed_prism_guard import components, excess
from choosing_pivot_polarities_before_exterior_pairs import named_two_sat
from conditional_implication_moments import restrict
from paying_for_unbalanced_branches_of_a_signed_prism_guard import (
    CombinedExtension, CombinedPair, budget, price)
from signed_gate_recovery_for_qhorn_prism_markers import SignedExtension, require


def settings(rows):
    """Lexicographic 2-SAT enumeration. The caller can stop at overflow."""
    names = sorted({abs(x) for c in rows for x in c})
    pairs = [(c[0],c[-1]) for c in rows]
    todo = [()]
    while todo:
        prefix = todo.pop()
        units = [(x,x) if b else (-x,-x) for x,b in zip(names,prefix)]
        if named_two_sat(names,pairs+units) is None:
            continue
        if len(prefix)==len(names):
            yield dict(zip(names,prefix,strict=True))
        else:
            todo.extend((prefix+(1,),prefix+(0,)))


def trial(rows,binary,stats,cap):
    """Price every setting even if different settings yield identical forests."""
    limit = budget(excess(rows))
    cost = 0
    arms = []
    for index,bits in enumerate(settings(binary),1):
        stats["settings"] += 1
        if index>cap:
            stats["overflow"] += 1
            return None
        residual = restrict(rows,bits)
        forest = components(residual)
        if forest is None:
            continue
        cost += price((forest,))
        if cost>=limit:
            stats["expensive"] += 1
            return None
        arms.append((bits,residual))
    return arms,cost


def compile_piece(n,rows,stats):
    """At most one joint branch per initial component. Cheap singletons first."""
    try:
        return [({},CombinedExtension(SimpleNamespace(n=n,clauses=rows)))]
    except ValueError as err:
        if "no strict combined drop" not in str(err):
            raise
    length = sum(map(len,rows))
    groups = components([c for c in rows if len(c)<=2])
    for binary in sorted(groups,key=lambda r:(-len(r),r)):
        stats["candidates"] += 1
        offer = trial(rows,binary,stats,length)
        if offer is None:
            continue
        arms,cost = offer
        try:
            compiled = [(bits,CombinedExtension(SimpleNamespace(n=n,clauses=residual)))
                        for bits,residual in arms]
        except ValueError as err:
            if "no strict combined drop" not in str(err):
                raise
            stats["unfinished"] += 1
            continue
        stats["accepted"] += 1
        stats["arms"] += len(compiled)
        stats["cost"] += cost
        stats["limit"] += budget(excess(rows))
        return compiled
    raise ValueError("no successful joint branch in this component")


class BinaryExtension(SignedExtension):
    def __init__(self,g):
        self.g = g
        self.stats = Counter()
        roots = components(g.clauses)
        if roots is None:
            self.parts = None
        else:
            self.parts = []
            for rows in roots:
                support = tuple(sorted({abs(t) for c in rows for t in c}))
                self.parts.append((support,compile_piece(g.n,rows,self.stats)))

    def solve(self,pins):
        require(all(1<=x<=self.g.n and b in (0,1) for x,b in pins.items()),"bad pin")
        if self.parts is None:
            return None
        result = dict(pins)
        for names,arms in self.parts:
            for bits,d in arms:
                if any(pins.get(x,b)!=b for x,b in bits.items()):
                    continue
                word = d.solve(pins|bits)
                if word is not None:
                    result.update((x,word[x-1]) for x in names)
                    break
            else:
                return None
        word = tuple(result.get(x,0) for x in range(1,self.g.n+1))
        assert all(word[x-1]==b for x,b in pins.items())
        assert all(any(word[abs(t)-1]==(t>0) for t in c) for c in self.g.clauses)
        return word

    def extension(self,prefix=()):
        return self.solve(dict(enumerate(prefix,1)))


class BinaryPair(CombinedPair):
    """Parse the signed guard and retain the earlier constructor on its full domain."""

    def __init__(self,rec):
        try:
            super().__init__(rec)
        except ValueError as err:
            if "no strict combined drop" not in str(err):
                raise
            self.other = BinaryExtension(self.g)
