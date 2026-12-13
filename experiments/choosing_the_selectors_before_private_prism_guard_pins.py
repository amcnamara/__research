"""Discover selector-first orders from the unpinned feasibility of signed interiors."""
from itertools import combinations_with_replacement, product
from types import SimpleNamespace

from a_common_horn_orientation_on_many_prism_selectors import (
    HornExtension, HornPair, SignedExtension, components, named_two_sat, parts,
    require, support)
from two_selector_boundaries_in_a_numbered_prism_guard import Attachment


def projection(ends, table):
    """Return the prohibitions, None for an empty table. Refuse nonbinary relations."""
    if not table:
        return None
    tests = []
    pairs = []
    for i,j in combinations_with_replacement(range(len(ends)),2):
        seen = {(bits[i],bits[j]) for bits in table}
        pairs.append((i,j,seen))
        for a,b in product((0,1),repeat=2):
            if (a,b) in seen or i==j and a!=b:
                continue
            tests.append((-ends[i] if a else ends[i], -ends[j] if b else ends[j]))
    for bits in product((0,1),repeat=len(ends)):
        if bits not in table and all((bits[i],bits[j]) in seen for i,j,seen in pairs):
            raise ValueError("unfixed relation loses information on pairs")
    return tests


class First:
    def __init__(self,rows):
        short = [c for c in rows if len(c)<=2]
        trials = sorted(components(short), key=lambda g:(-len(g),g))
        if len(trials)>1:
            trials.append(short)
        limit = sum(map(len,rows))
        for group in trials:
            names = support(group)
            split = parts(rows,names)
            if split is None:
                continue
            binary,bags = split
            if any(1 << len(names & support(bag)) > limit for bag in bags):
                continue
            try:
                blocks = [Attachment(bag,names) for bag in bags]
                rules = [projection(b.ends,b.feasible({})) for b in blocks]
            except ValueError as exc:
                if not any(t in str(exc) for t in ("no strict combined drop",
                                                    "unfixed relation loses information")):
                    raise
                continue
            self.names,self.blocks,self.rules = names,blocks,rules
            self.binary = None if None in rules else binary+[c for group in rules for c in group]
            return
        raise ValueError("no certified selector-first order")

    def ordered(self,pins):
        require(self.names<=pins.keys() or pins.keys()<=self.names,"private pin before selectors")
        if self.binary is None:
            return None
        units = [(x,x) if b else (-x,-x) for x,b in pins.items() if x in self.names]
        out = named_two_sat(self.names,self.binary+units)
        if out is None:
            return None
        for block in self.blocks:
            key = tuple(out[x] for x in block.ends)
            fixed = {i:pins[x] for x,i in block.local.items() if x in pins}
            answer = block.tests[key].solve(fixed)
            if answer is None:
                # At the selector stage the projection already promised this word.
                assert fixed
                return None
            out.update({x:answer[i-1] for x,i in block.local.items()})
        return out


class OrderedExtension(SignedExtension):
    """Accept prefixes in self.order. Always return words in recovered name order."""
    def __init__(self,g):
        self.g = g
        self.parts = []
        first = set()
        roots = components(g.clauses)
        self.closed = roots is None
        for rows in roots or ():
            try:
                old = HornExtension(SimpleNamespace(n=g.n,clauses=rows))
            except ValueError as exc:
                if "no certified common Horn orientation" not in str(exc):
                    raise
                rule = First(rows)
                first.update(rule.names)
                self.parts.append((support(rows),rule))
            else:
                self.parts.append((support(rows),old))
        self.order = tuple(sorted(first))+tuple(i for i in range(1,g.n+1) if i not in first)

    def extension(self,prefix=()):
        require(len(prefix)<=len(self.order) and all(v in (0,1) for v in prefix),"bad prefix")
        if self.closed:
            return None
        pins = dict(zip(self.order,prefix))
        out = dict(pins)
        for scope,rule in self.parts:
            local = {x:pins[x] for x in scope if x in pins}
            if isinstance(rule,First):
                ans = rule.ordered(local)
                if ans is None:
                    return None
                out.update(ans)
            else:
                ans = rule.solve(local)
                if ans is None:
                    return None
                out.update((x,ans[x-1]) for x in scope)
        word = tuple(out.get(i,0) for i in range(1,self.g.n+1))
        assert all(word[x-1]==b for x,b in pins.items())
        assert all(any(word[abs(t)-1]==(t>0) for t in c) for c in self.g.clauses)
        return word

    def inputs(self):
        positions = dict(zip(self.order,range(self.g.n)))
        for packed in super().inputs():
            yield tuple(packed[positions[i]] for i in range(1,self.g.n+1))


class OrderedPair(HornPair):
    def __init__(self,rec):
        try:
            super().__init__(rec)
        except ValueError as exc:
            if "no certified common Horn orientation" not in str(exc):
                raise
            self.other = OrderedExtension(self.g)
