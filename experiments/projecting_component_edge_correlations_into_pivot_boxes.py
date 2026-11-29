"""Construct signed edge probabilities from the measured exterior component and a row box."""

from collections import Counter
from fractions import Fraction as Q
from math import ceil, lcm

from critical_bias_of_independent_exterior_components import word_from_banks
from recovering_signed_five_row_paths import recover_printed_junctions
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word
from small_components_of_the_balanced_exterior import ExteriorComponents


class InfeasibleBox(ValueError):
    def __init__(self, direction, vertex_minimum, box_maximum):
        super().__init__("a separating direction proves the edge-correlation box infeasible")
        self.direction = tuple(direction)
        self.vertex_minimum = vertex_minimum
        self.box_maximum = box_maximum


def signed_cut_vertices(sites, rows):
    """Represent each complementary pair by the word with its last named bit zero."""
    position = {v:i for i,v in enumerate(sites)}
    masks = [(1 << position[abs(a)]) | (1 << position[abs(b)]) for _,a,b in rows]
    sign = [1 if (a<0) == (b<0) else -1 for _,a,b in rows]
    return [tuple(s if (bits&mask).bit_count() % 2 == 0 else -s for mask,s in zip(masks,sign))
            for bits in range(1 << (len(sites)-1))]


def projected_bank(sites, rows, bounds, tolerance, max_rounds=None):
    """Return fair-site word weights or a strict rational separating hyperplane."""
    tolerance = Q(tolerance)
    bounds = [(Q(l),Q(h)) for l,h in bounds]
    if (not rows or len(rows) != len(bounds) or not 0 < tolerance <= 2
            or any(not -1 <= l <= h <= 1 for l,h in bounds)):
        raise ValueError("valid row bounds and positive tolerance at most two are required")
    den = lcm(*(x.denominator for pair in bounds for x in pair))
    boxes = [(int(l*den),int(h*den)) for l,h in bounds]
    vertices = signed_cut_vertices(sites, rows)
    chosen = Counter()
    totals = [0]*len(rows)
    limit = ceil(4*len(rows)/tolerance**2)
    if max_rounds is not None:
        if max_rounds < 1:
            raise ValueError("positive optional iteration budget required")
        limit = min(limit,max_rounds)
    for t in range(limit+1):
        scaled = [den*x for x in totals]
        projected = [min(max(value,t*l),t*h) for value,(l,h) in zip(scaled,boxes)]
        residual = [a-b for a,b in zip(scaled,projected)]
        excess = max(map(abs,residual))
        if t and excess*tolerance.denominator <= den*t*tolerance.numerator:
            complement = (1 << len(sites))-1
            bank = [(atom,Q(count,2*t)) for rep,count in sorted(chosen.items())
                    for atom in (rep,rep^complement)]
            return bank, t, Q(excess,den*t)
        if t == limit:
            raise ValueError("iteration budget exhausted before the requested enclosure")
        nonzero = [(i,r) for i,r in enumerate(residual) if r]
        def score(bits):
            return sum(vertices[bits][i]*r for i,r in nonzero)
        bits = min(range(len(vertices)),key=score)
        if t:
            vertex_minimum = score(bits)
            box_maximum = sum(r*(h if r>=0 else l) for r,(l,h) in zip(residual,boxes))
            if den*vertex_minimum > box_maximum:
                raise InfeasibleBox(residual,vertex_minimum,Q(box_maximum,den))
        chosen[bits] += 1
        totals = [a+b for a,b in zip(totals,vertices[bits])]
    raise ArithmeticError("unreachable iteration state")


def critical_box_word(clauses, radius=Q(1,5), tolerance=Q(1,100), reference=None,
                      two_sided=True, half=15, max_sites=None, max_rounds=None):
    radius = Q(radius)
    if not 0 < radius <= 1:
        raise ValueError("the requested edge correlation must be in (0,1]")
    model = ExteriorComponents(clauses,half)
    reference = dict.fromkeys(model.pivots,0) if reference is None else reference
    if any(reference[p] not in (0,1) for p in model.pivots):
        raise ValueError("the reference must specify a binary value at every pivot")
    site_cap = max(2,len(model.rows).bit_length()) if max_sites is None else max_sites
    banks, enclosures = {}, {}
    for c,sites in model.sites.items():
        if len(sites) > site_cap:
            raise ValueError("the component exceeds the measured enumeration budget")
        rows = model.by_component[c]
        if len(rows) != len({abs(p) for p,_,_ in rows}):
            raise ValueError("distinct components are required at each pivot")
        bounds = []
        for p,_,_ in rows:
            if reference[abs(p)] == (p<0):
                bounds.append((-radius,-radius))
            else:
                bounds.append((radius if two_sided else -radius,radius))
        bank,rounds,violation = projected_bank(sites,rows,bounds,tolerance,max_rounds)
        banks[c] = bank
        enclosures[c] = rounds,violation
    loss,word,mean,rates = word_from_banks(model,banks)
    return loss,word,mean,rates,enclosures


def physical_box_word(printed,**options):
    printed = tuple(tuple(row) for row in printed)
    rows,decorated,mapping = recover_printed_junctions(printed)
    loss,raw,mean,rates,cert = critical_box_word(rows,**options)
    return loss,_physical_word(printed,rows,decorated,mapping,raw,loss),mean,rates,cert
