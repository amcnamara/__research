"""Use one verified selector orientation for all deletions and pin queries."""
from itertools import combinations,product
from types import SimpleNamespace

from branching_on_components_of_a_received_signed_prism_guard import components
from choosing_pivot_polarities_before_exterior_pairs import named_two_sat
from reusing_a_prism_guard_forest_after_deleting_rows import DeletionForest
from signed_gate_recovery_for_qhorn_prism_markers import SignedExtension,require
from two_selector_boundaries_in_a_numbered_prism_guard import (
    BoundaryExtension,BoundaryPair,parts,support)


def hit(c,bits):
    return any(bits[abs(t)]==(t>0) for t in c)


def heads(c,high):
    return {abs(t) for t in c if high[abs(t)]==(t>0)}


def orientation(names,clauses,pairs=()):
    tests = {(-x,-y) for c in clauses for x,y in combinations(c,2) if abs(x)!=abs(y)}
    tests.update((-x,-y) for x,y in pairs if abs(x)!=abs(y))
    return named_two_sat(names,sorted(tests))


class Interior:
    def __init__(self,bag,names):
        self.gates = [tuple(t for t in c if abs(t) in names) for c in bag]
        tails = [tuple(t for t in c if abs(t) not in names) for c in bag]
        self.keys = tuple(map(frozenset,tails))
        self.solver = DeletionForest(tails)
        self.gated = [j for j,c in enumerate(self.gates) if c]

    def requirements(self,shrink):
        for j in self.gated:
            yield from combinations(self.gates[j],2)
        for i,j in combinations(self.gated,2):
            u,v = self.keys[i],self.keys[j]
            if not shrink or not (u<=v or v<=u):
                yield from product(self.gates[i],self.gates[j])

    def evaluate(self,bits,pins,shrink=True):
        active = {i for i,c in enumerate(self.gates) if not hit(c,bits)}
        value = self.solver.solve(active,pins)
        if value is not None:
            return value,None
        if shrink:
            # Keep an antichain of signed clauses. Equal tails need only
            # one active occurrence. Future calls recompute the antichain.
            kept = []
            for j in sorted(active,key=lambda j:(len(self.keys[j]),j)):
                if not any(self.keys[i]<=self.keys[j] for i in kept):
                    kept.append(j)
            active = kept
        return None,tuple(sorted({t for j in active for t in self.gates[j]}))


class HornJoins:
    """No selector names or orientation are supplied."""
    def __init__(self,rows,*,shrink=True):
        short = [c for c in rows if len(c)<=2]
        trials = sorted(components(short),key=lambda g:(-len(g),g))
        if len(trials)>1:
            trials.append(short)
        self.shrink = shrink
        for group in trials:
            names = support(group)
            split = parts(rows,names)
            if split is None:
                continue
            binary,bags = split
            try:
                sites = [Interior(bag,names) for bag in bags]
            except ValueError as exc:
                if "no deletion-stable branch" not in str(exc):
                    raise
                continue
            pairs = (p for block in sites for p in block.requirements(shrink))
            high = orientation(names,binary,pairs)
            if high is None:
                continue
            self.names,self.binary,self.sites,self.high = names,binary,sites,high
            return
        raise ValueError("no certified common Horn orientation")

    def query(self,bits,pins):
        out = dict(bits)
        for site in self.sites:
            answer,conflict = site.evaluate(bits,pins,self.shrink)
            if answer is None:
                return None,conflict
            out.update(answer)
        return out,None

    def solve(self,pins):
        clauses = self.binary+[(x if b else -x,) for x,b in pins.items() if x in self.names]
        bits = {x:1-self.high[x] for x in self.names}
        for _ in range(1+len(self.names)):
            conflict = next((c for c in clauses if not hit(c,bits)),None)
            if conflict is None:
                word,conflict = self.query(bits,pins)
                if word is not None:
                    return word
            assert not hit(conflict,bits)
            up = heads(conflict,self.high)
            assert len(up)<=1
            if not up:
                return None
            x, = up
            bits[x] = self.high[x]
        raise ArithmeticError("more promotions than selector bits")


class HornExtension(SignedExtension):
    def __init__(self,g):
        self.g = g
        roots = components(g.clauses)
        self.parts = None if roots is None else []
        for rows in roots or ():
            try:
                old = BoundaryExtension(SimpleNamespace(n=g.n,clauses=rows))
            except ValueError as err:
                if "no accepted two-selector separation" not in str(err):
                    raise
                self.parts.append((None,HornJoins(rows)))
            else:
                self.parts.append((support(rows),old))

    def solve(self,pins):
        require(all(1<=x<=self.g.n and b in (0,1) for x,b in pins.items()),"bad pin")
        if self.parts is None:
            return None
        out = dict(pins)
        for scope,test in self.parts:
            solution = test.solve(pins)
            if solution is None:
                return None
            if scope is None:
                out.update(solution)
            else:
                out.update((x,solution[x-1]) for x in scope)
        word = tuple(out.get(i,0) for i in range(1,self.g.n+1))
        assert all(word[i-1]==b for i,b in pins.items())
        assert all(any(word[abs(t)-1]==(t>0) for t in c) for c in self.g.clauses)
        return word

    def extension(self,prefix=()):
        return self.solve(dict(enumerate(prefix,1)))


class HornPair(BoundaryPair):
    def __init__(self,rec):
        try:
            super().__init__(rec)
        except ValueError as exc:
            if "no accepted two-selector separation" not in str(exc):
                raise
            self.other = HornExtension(self.g)
