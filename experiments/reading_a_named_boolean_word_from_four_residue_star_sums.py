"""Recover one mod-four realization from the received signed stars and round its exterior."""

from collections import defaultdict

from gaussian_witnesses_on_signed_ordinary_triples import loss
from high_girth_tables_for_balanced_pivot_sources import optimal_word
from recovering_signed_five_row_paths import recover_printed_junctions
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word
from small_components_of_the_balanced_exterior import ExteriorComponents
from synthesizing_pauli_clause_updates import mod_four


class SignedFourChecks:
    def __init__(self, rows, half=15):
        self.model = ExteriorComponents(rows,half)
        self.sites = sorted(v for sites in self.model.sites.values() for v in sites)
        self.pivots = sorted(self.model.pivots)
        slots = defaultdict(list)
        for p,a,b in self.model.rows:
            slots[abs(p)].extend((a,b))
        self.slots = dict(slots)

    def profile(self, colors):
        return {p:sum((1 if lit>0 else -1)*colors[abs(lit)] for lit in self.slots[p]) % 4
                for p in self.pivots}

    def realize(self, target, *, partial=False):
        names = set(target)
        available = set(self.pivots)
        if not names <= available or (not partial and names != available):
            raise ValueError("the prescribed residues must use the named pivots")
        if any(t not in range(4) for t in target.values()):
            raise ValueError("each prescribed value must be a residue from zero to three")
        position = {v:i for i,v in enumerate(self.sites)}
        equations = []
        for p in sorted(names):
            row = [0]*len(self.sites)
            for lit in self.slots[p]:
                row[position[abs(lit)]] += 1 if lit>0 else -1
            equations.append(row+[target[p]])
        solution = mod_four(equations,len(self.sites))
        if solution is None:
            return None
        colors = dict(zip(self.sites,solution,strict=True))
        realized = self.profile(colors)
        if any(realized[p] != t for p,t in target.items()):
            raise ArithmeticError("the modular preimage failed on the stated signed slots")
        return colors

    def round_word(self, colors, *, fill=None):
        even = {v for v in self.sites if colors[v]%2 == 0}
        if fill is None:
            fill = dict.fromkeys(even,0)
        if set(fill) != even or any(b not in (0,1) for b in fill.values()):
            raise ValueError("the free Boolean bits are exactly the even-residue exterior names")
        exterior = {v:int(colors[v] == 1) for v in self.sites} | fill
        word = optimal_word(self.model.rows,exterior)
        return loss(self.model.rows,word),word


def native_word(printed,profile, *, partial=False):
    rows,kind,mapping = recover_printed_junctions(printed)
    checks = SignedFourChecks(rows)
    named = {abs(mapping[p]):p for p in checks.pivots}
    if not set(profile) <= set(named) or (not partial and set(profile) != set(named)):
        raise ValueError("the profile must be indexed by the observed physical pivot names")
    colors = checks.realize({named[v]:t for v,t in profile.items()},partial=partial)
    if colors is None:
        return None
    cost,word = checks.round_word(colors)
    return _physical_word(printed,rows,kind,mapping,word,cost),cost,sum(t%2==0 for t in colors.values())
