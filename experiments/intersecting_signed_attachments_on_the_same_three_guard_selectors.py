"""Recover selector equations by testing whole intersections in the primary name order."""
from itertools import product

from choosing_the_selectors_before_private_prism_guard_pins import (
    Attachment, First, HornExtension, OrderedExtension, OrderedPair, SimpleNamespace,
    components, named_two_sat, parts, require, support)
from conditional_implication_moments import solve_gf2


def intersect(groups,ends,allowed):
    if ends in groups:
        groups[ends].intersection_update(allowed)
    else:
        groups[ends] = set(allowed)


def pack(ends,bits):
    return sum(1<<(x-1) for x,b in zip(ends,bits,strict=True) if b)


def equations(ends,allowed):
    """Return exactly the relation or decline, never silently take its affine hull."""
    if not allowed:
        return [(0,1)]
    slots = {pack(ends,x) for x in allowed}
    cube = [pack(ends,x) for x in product((0,1),repeat=len(ends))]
    rows = []
    for mask in cube[1:]:
        values = {(mask&w).bit_count()%2 for w in slots}
        if len(values)==1:
            rows.append((mask,values.pop()))
    for w in cube:
        if w not in slots and all((mask&w).bit_count()%2==rhs for mask,rhs in rows):
            raise ValueError("nonaffine selector group")
    return rows


def restrict_groups(groups,binary,fixed):
    """Intersect again when dropping forced coordinates creates equal supports."""
    out = {}
    for ends,words in groups.items():
        keep = tuple(x for x in ends if x not in fixed)
        short = [tuple(b for x,b in zip(ends,w) if x not in fixed)
                 for w in words if all(fixed.get(x,b)==b for x,b in zip(ends,w))]
        intersect(out,keep,short)
    for c in binary:
        if any(fixed.get(abs(t))==(t>0) for t in c):
            continue
        row = tuple(t for t in c if abs(t) not in fixed)
        keep = tuple(sorted(set(map(abs,row))))
        good = [w for w in product((0,1),repeat=len(keep))
                if any(w[keep.index(abs(t))]==(t>0) for t in row)]
        intersect(out,keep,good)
    return out


def compile_checks(names,groups,binary):
    # Compute the backbone of the pure selector clauses by actual binary solves.
    fixed = {}
    seed = named_two_sat(names,binary)
    if seed is None:
        return None,fixed
    for x in sorted(names):
        t = x if not seed[x] else -x
        if named_two_sat(names,binary+[(t,t)]) is None:
            fixed[x] = seed[x]
    tests = restrict_groups(groups,binary,fixed)
    if not all(tests.values()):
        return None,fixed
    rows = [(1<<(x-1),b) for x,b in fixed.items()]
    for ends,words in tests.items():
        rows.extend(equations(ends,words))
    return tuple(rows),fixed


class Joint(First):
    """Retain each interior separately after recovering its joint support test."""
    def __init__(self,rows):
        short = [c for c in rows if len(c)<=2]
        trials = sorted(components(short),key=lambda g:(-len(g),g))
        if len(trials)>1:
            trials.append(short)
        for group in trials:
            names = support(group)
            split = parts(rows,names)
            if split is None:
                continue
            binary,bags = split
            if any(len(names & support(bag))>3 for bag in bags):
                continue
            try:
                blocks = [Attachment(bag,names) for bag in bags]
                groups = {}
                for block in blocks:
                    intersect(groups,block.ends,block.feasible({}))
                self.rows,self.fixed = compile_checks(names,groups,binary)
            except ValueError as err:
                if not any(t in str(err) for t in ("no strict combined drop",
                                                   "nonaffine selector group")):
                    raise
                continue
            self.names,self.blocks,self.groups = names,blocks,groups
            return
        raise ValueError("no verified intersection on at most three ends")

    def ordered(self,pins):
        require(self.names<=pins.keys() or pins.keys()<=self.names,"private pin before selectors")
        if self.rows is None:
            return None
        units = tuple((1<<(x-1),b) for x,b in pins.items() if x in self.names)
        value = solve_gf2(self.rows+units)
        if value is None:
            return None
        out = {x:(value>>(x-1))&1 for x in self.names}
        for block in self.blocks:
            key = tuple(out[x] for x in block.ends)
            fixed = {i:pins[x] for x,i in block.local.items() if x in pins}
            answer = block.tests[key].solve(fixed)
            if answer is None:
                assert fixed
                return None
            out.update({x:answer[i-1] for x,i in block.local.items()})
        return out


class JointExtension(OrderedExtension):
    def __init__(self,g):
        self.g = g
        self.parts = []
        first = set()
        roots = components(g.clauses)
        self.closed = roots is None
        for rows in roots or ():
            try:
                rule = HornExtension(SimpleNamespace(n=g.n,clauses=rows))
            except ValueError as exc:
                if "no certified common Horn orientation" not in str(exc):
                    raise
                try:
                    rule = First(rows)
                except ValueError as err:
                    if "no certified selector-first order" not in str(err):
                        raise
                    rule = Joint(rows)
                first.update(rule.names)
            self.parts.append((support(rows),rule))
        self.order = tuple(sorted(first))+tuple(i for i in range(1,g.n+1) if i not in first)


class JointPair(OrderedPair):
    def __init__(self,rec):
        try:
            super().__init__(rec)
        except ValueError as err:
            if "no certified selector-first order" not in str(err):
                raise
            self.other = JointExtension(self.g)
