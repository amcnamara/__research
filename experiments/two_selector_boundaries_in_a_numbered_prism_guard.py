"""Project each received attachment to at most two selectors under current pins."""
from itertools import product
from types import SimpleNamespace

from branching_on_components_of_a_received_signed_prism_guard import components
from branching_on_visible_binary_effects_in_prism_guards import EffectExtension, EffectPair
from choosing_pivot_polarities_before_exterior_pairs import named_two_sat
from conditional_implication_moments import restrict
from paying_for_unbalanced_branches_of_a_signed_prism_guard import CombinedExtension
from signed_gate_recovery_for_qhorn_prism_markers import SignedExtension, require


def support(rows):
    return frozenset(abs(t) for row in rows for t in row)


def parts(rows,selectors):
    """Cut incidence at selector names. Preserve distinct occurrences."""
    inside = []
    edges = []
    for row in rows:
        tail = tuple(t for t in row if abs(t) not in selectors)
        if tail:
            edges.append((tail,row))
        elif 1<=len(row)<=2:
            inside.append((row[0],row[-1]))
        else:
            return None
    scopes = [support(piece) for piece in components([edge for edge,row in edges])]
    group = {x:i for i,scope in enumerate(scopes) for x in scope}
    bags = [[] for _ in scopes]
    for tail,row in edges:
        bags[group[abs(tail[0])]].append(row)
    return inside,bags


class Attachment:
    """One fixed exterior scope, including any names lost on some settings."""

    def __init__(self,rows,selectors):
        scope = support(rows)
        self.ends = tuple(sorted(scope & selectors))
        self.local = dict(zip(sorted(scope-selectors),range(1,len(scope)+1)))
        self.tests = {}
        for choice in product((0,1),repeat=len(self.ends)):
            fixed = dict(zip(self.ends,choice))
            residual = tuple(tuple(self.local[abs(x)] if x>0 else -self.local[-x]
                                   for x in c) for c in restrict(rows,fixed))
            self.tests[choice] = CombinedExtension(SimpleNamespace(n=len(self.local),clauses=residual))

    def feasible(self,pins):
        here = {j:pins[x] for x,j in self.local.items() if x in pins}
        table = {}
        for choice,test in self.tests.items():
            word = test.solve(here)
            if word is not None:
                table[choice] = {x:word[j-1] for x,j in self.local.items()}
        return table


class TwoEnds:
    def __init__(self,rows):
        short = [row for row in rows if len(row)<=2]
        groups = sorted(components(short),key=lambda cs:(-len(cs),cs))
        if len(groups)>1:
            groups.append(short)
        for group in groups:
            names = support(group)
            trial = parts(rows,names)
            if trial is None:
                continue
            inside,bags = trial
            if any(len(support(bag)&names)>2 for bag in bags):
                continue
            try:
                pieces = [Attachment(bag,names) for bag in bags]
            except ValueError as err:
                if "no strict combined drop" not in str(err):
                    raise
                continue
            self.names,self.inside,self.pieces = names,inside,pieces
            return
        raise ValueError("no accepted two-selector separation")

    def project(self,pins):
        binary = self.inside+[(x,x) if b else (-x,-x) for x,b in pins.items() if x in self.names]
        tables = []
        for piece in self.pieces:
            table = piece.feasible(pins)
            if not table:
                return None
            tables.append(table)
            for choice in piece.tests:
                if choice not in table:
                    # At least one endpoint must differ from this forbidden choice.
                    missing = tuple(-x if b else x for x,b in zip(piece.ends,choice))
                    binary.append((missing[0],missing[-1]))
        return binary,tables

    def solve(self,pins):
        system = self.project(pins)
        if system is None:
            return None
        binary,tables = system
        bits = named_two_sat(self.names,binary)
        if bits is None:
            return None
        for piece,table in zip(self.pieces,tables,strict=True):
            bits.update(table[tuple(bits[x] for x in piece.ends)])
        return bits


class BoundaryExtension(SignedExtension):
    """Keep every earlier accepted component. Seek a separation on a refusal."""
    def __init__(self,g):
        self.g = g
        roots = components(g.clauses)
        self.parts = None if roots is None else []
        for rows in roots or ():
            try:
                old = EffectExtension(SimpleNamespace(n=g.n,clauses=rows))
            except ValueError as err:
                if "no affordable list of binary effects" not in str(err):
                    raise
                self.parts.append((None,TwoEnds(rows)))
            else:
                self.parts.append((support(rows),old))

    def solve(self,pins):
        require(all(1<=x<=self.g.n and b in (0,1) for x,b in pins.items()),"bad pin")
        if self.parts is None:
            return None
        out = dict(pins)
        for scope,part in self.parts:
            word = part.solve(pins)
            if word is None:
                return None
            if scope is None:
                out.update(word)
            else:
                out.update((x,word[x-1]) for x in scope)
        bits = tuple(out.get(x,0) for x in range(1,self.g.n+1))
        assert all(bits[x-1]==b for x,b in pins.items())
        assert all(any(bits[abs(x)-1]==(x>0) for x in row) for row in self.g.clauses)
        return bits

    def extension(self,prefix=()):
        return self.solve(dict(enumerate(prefix,1)))


class BoundaryPair(EffectPair):
    def __init__(self,rec):
        try:
            super().__init__(rec)
        except ValueError as err:
            if "no affordable list of binary effects" not in str(err):
                raise
            self.other = BoundaryExtension(self.g)
