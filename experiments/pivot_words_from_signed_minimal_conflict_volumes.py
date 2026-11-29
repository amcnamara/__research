"""Read minimal binary conflicts, choose the lighter signed volume, and score the native word."""

from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from itertools import product

import networkx as nx

from choosing_pivot_polarities_before_exterior_pairs import named_two_sat
from recovering_signed_five_row_paths import recover_printed_junctions
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word
from small_components_of_the_balanced_exterior import ExteriorComponents


def minimal_conflicts(sites, rows, budget):
    """Downward closure of the masks covered by one exterior word."""
    if len({abs(p) for p, _, _ in rows}) != len(rows):
        raise ValueError("minimal pivot events require distinct contacts in each component")
    pairs = [(a,b) for _,a,b in rows]
    if len(rows)==1 or named_two_sat(sites,pairs) is not None:
        return ()
    if max(len(rows),len(sites))>budget:
        raise ValueError("the observed local table exceeds its bit budget")
    size = 1<<len(rows)
    allowed = bytearray(size)
    for bits in product((0,1),repeat=len(sites)):
        y = dict(zip(sites,bits))
        good = sum((y[abs(a)] != int(a<0) or y[abs(b)] != int(b<0)) << i for i,(a,b) in enumerate(pairs))
        allowed[good] = 1
    for i in range(len(rows)):
        bit = 1<<i
        for start in range(0,size,2*bit):
            for mask in range(start,start+bit):
                allowed[mask] |= allowed[mask|bit]
    conflicts = []
    for mask,value in enumerate(allowed):
        if value:
            continue
        indices = [i for i in range(len(rows)) if mask>>i&1]
        if all(allowed[mask^(1<<i)] for i in indices):
            conflicts.append(tuple(sorted(rows[i][0] for i in indices)))
    return tuple(conflicts)


def rook_phases(model):
    """Recognize the nine-site balanced complete graph up to frames and permutations."""
    reference = nx.cartesian_product(nx.complete_graph(3),nx.complete_graph(3))
    phases = {}
    for c,sites in model.sites.items():
        rows = model.by_component[c]
        if len(sites)!=9 or len(rows)!=36:
            continue
        if len({frozenset((abs(a),abs(b))) for _,a,b in rows})!=36:
            continue
        if len({abs(p) for p,_,_ in rows})!=36:
            continue
        relative = {}
        root = sites[0]
        for _,a,b in rows:
            if root in (abs(a),abs(b)):
                other = abs(b) if abs(a)==root else abs(a)
                relative[other] = int((a<0)^(b<0))
        base = {root:0} | relative
        if any((base[abs(a)]^(a<0)) != (base[abs(b)]^(b<0)) for _,a,b in rows):
            continue
        same = nx.Graph()
        same.add_nodes_from(sites)
        same.add_edges_from((abs(a),abs(b)) for _,a,b in rows if base[abs(a)]^(a<0))
        if nx.is_isomorphic(reference,same):
            phases[c] = base
    return phases


@dataclass
class VolumeWord:
    pivots: dict
    difference: dict
    unpaired_events: tuple
    cancelled_components: int
    loss: int
    word: dict


def volume_word(clauses, budget, *, activity=Fraction(1,2), half=15):
    activity = Fraction(activity)
    if not 0<activity<1:
        raise ValueError("the event activity must lie strictly between zero and one")
    model = ExteriorComponents(clauses,half)
    # Every rooted edge in this one recognized signed type has the same whole size histogram.
    # Cancel only if its contributions to both signs of *each actual pivot* agree exactly.
    phases = rook_phases(model)
    balance = Counter()
    for c in phases:
        for p,_,_ in model.by_component[c]:
            balance[abs(p)] += 1 if p>0 else -1
    skip = set(phases) if not any(balance.values()) else set()
    difference = dict.fromkeys(model.pivots,Fraction())
    events = []
    for c,sites in model.sites.items():
        if c in skip:
            continue
        for row in minimal_conflicts(sites,model.by_component[c],budget):
            weight = activity**len(row)
            events.append(row)
            for p in row:
                difference[abs(p)] += weight if p>0 else -weight
    # A positive literal is active at zero. Activate the side of smaller volume.
    pins = {p:int(difference[p]>0) for p in model.pivots}
    loss,word = model.complete_pivots(pins,budget)
    return VolumeWord(pins,difference,tuple(events),len(skip),loss,word)


def two_phase_word(clauses, budget, *, half=15):
    """Require every recovered nine-site component to use one of its two equal-literal words."""
    model = ExteriorComponents(clauses,half)
    phases = rook_phases(model)
    next_name = 1 + max((abs(v) for row in model.rows for v in row),default=0)
    selectors = {c:next_name+i for i,c in enumerate(phases)}
    binary = []
    for c,base in phases.items():
        for p,a,_ in model.by_component[c]:
            critical_at_base = base[abs(a)] == int(a<0)
            binary.append((p,selectors[c] if critical_at_base else -selectors[c]))
    chosen = named_two_sat(model.pivots|set(selectors.values()),binary)
    if chosen is None:
        return None
    pins = {p:chosen[p] for p in model.pivots}
    loss,word = model.complete_pivots(pins,budget)
    return loss,word


def native_volume_word(printed,budget,*,phase=False,half=15):
    printed = tuple(tuple(row) for row in printed)
    rows,decorated,mapping = recover_printed_junctions(printed)
    if phase:
        solved = two_phase_word(rows,budget,half=half)
        if solved is None:
            return None
        loss,word = solved
    else:
        solved = volume_word(rows,budget,half=half)
        loss,word = solved.loss,solved.word
    return loss,_physical_word(printed,rows,decorated,mapping,word,loss)
