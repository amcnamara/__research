"""Join the visible ORs of a binary component. Keep every witness under prefix pins."""
from collections import Counter, defaultdict
from types import SimpleNamespace

from branching_on_few_assignments_of_a_binary_prism_component import (
    BinaryPair, compile_piece)
from branching_on_components_of_a_received_signed_prism_guard import components, excess
from choosing_pivot_polarities_before_exterior_pairs import named_two_sat
from paying_for_unbalanced_branches_of_a_signed_prism_guard import (
    CombinedExtension, budget, price)
from signed_gate_recovery_for_qhorn_prism_markers import SignedExtension, require


def split_rows(rows,group):
    names = frozenset(abs(t) for c in group for t in c)
    tests = [(c[0],c[-1]) for c in group]
    base = []
    visible = defaultdict(list)
    for row in rows:
        inside = tuple(sorted(t for t in row if abs(t) in names))
        if not inside:
            base.append(row)
        elif len(inside)>2:
            return None
        elif len(row)>2:
            visible[inside].append(tuple(t for t in row if abs(t) not in names))
        else:
            # Unit and pair rows touching this connected binary component
            # already occur in group. Their multiplicities do not change SAT.
            assert len(row)==len(inside)
    return names,tests,base,visible


def effects(names,tests,visible):
    """Each leaf is one realizable pattern, never one chosen binary witness."""
    order = tuple(sorted(visible))
    stack = [((),tests)]
    while stack:
        pattern,required = stack.pop()
        if named_two_sat(names,required) is None:
            continue
        if len(pattern)==len(order):
            yield required,tuple(key for key,b in zip(order,pattern) if not b)
        else:
            sub = order[len(pattern)]
            stack.append((pattern+(1,),required+[(sub[0],sub[-1])]))
            stack.append((pattern+(0,),required+[(-x,-x) for x in sub]))


def offer(rows,group,stats):
    compiled = split_rows(rows,group)
    if compiled is None:
        stats["arity"] += 1
        return None
    names,tests,base,visible = compiled
    cap = sum(map(len,rows))
    limit = budget(excess(rows))
    arms = []
    cost = 0
    for index,(required,empty) in enumerate(effects(names,tests,visible),1):
        stats["visited"] += 1
        if index>cap:
            stats["effect_overflow"] += 1
            return None
        residual = base+[row for key in empty for row in visible[key]]
        cost += price((components(residual),))
        if cost>=limit:
            stats["effect_price"] += 1
            return None
        arms.append((required,residual))
    return names,arms,cost,limit


def compile_effects(n,rows,stats):
    try:
        fixed = compile_piece(n,rows,stats)
    except ValueError as exc:
        if "no successful joint branch" not in str(exc):
            raise
    else:
        return [(frozenset(bits),[(x,x) if b else (-x,-x) for x,b in bits.items()],d)
                for bits,d in fixed]
    for group in sorted(components([c for c in rows if len(c)<=2]),
                        key=lambda r:(-len(r),r)):
        stats["groups"] += 1
        result = offer(rows,group,stats)
        if result is None:
            continue
        names,arms,cost,limit = result
        try:
            choices = [(names,required,CombinedExtension(SimpleNamespace(n=n,clauses=rest)))
                       for required,rest in arms]
        except ValueError as exc:
            if "no strict combined drop" not in str(exc):
                raise
            stats["effect_decline"] += 1
            continue
        stats["effects"] += len(arms)
        stats["paid"] += cost
        stats["budget"] += limit
        return choices
    raise ValueError("no affordable list of binary effects")


class EffectExtension(SignedExtension):
    def __init__(self,g):
        self.g = g
        self.stats = Counter()
        roots = components(g.clauses)
        self.parts = None if roots is None else [
            (frozenset(abs(t) for c in rows for t in c),compile_effects(g.n,rows,self.stats))
            for rows in roots]

    def solve(self,pins):
        require(all(1<=x<=self.g.n and b in (0,1) for x,b in pins.items()),"bad pin")
        if self.parts is None:
            return None
        out = dict(pins)
        for support,choices in self.parts:
            for names,required,tree in choices:
                units = [(x,x) if b else (-x,-x) for x,b in pins.items() if x in names]
                # Re-solve under all present pins, even on names invisible to the outside.
                internal = named_two_sat(names,required+units) if names else {}
                if internal is None:
                    continue
                external = tree.solve(pins|internal)
                if external is not None:
                    out.update((x,external[x-1]) for x in support)
                    break
            else:
                return None
        word = tuple(out.get(x,0) for x in range(1,self.g.n+1))
        assert all(word[x-1]==b for x,b in pins.items())
        assert all(any(word[abs(x)-1]==(x>0) for x in row) for row in self.g.clauses)
        return word

    def extension(self,prefix=()):
        return self.solve(dict(enumerate(prefix,1)))


class EffectPair(BinaryPair):
    """The recovered service rows and tap suffice, exactly as for BinaryPair."""

    def __init__(self,rec):
        try:
            super().__init__(rec)
        except ValueError as exc:
            if "no successful joint branch" not in str(exc):
                raise
            self.other = EffectExtension(self.g)
