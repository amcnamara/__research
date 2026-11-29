"""Exact conditional loss tails and a global deletion budget for complete signed pivot samples."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import chain, product
from math import ceil, comb, isqrt

from global_events_in_the_compact_bank_sampler import BankTrials
from high_girth_tables_for_balanced_pivot_sources import demand_price
from whole_component_pivot_laws import model_from_rows


def convolve(a, b):
    out = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                out[i+j] += x*y
    return out


def lesser_distribution(rates):
    half = len(rates)//2
    tails = []
    for side in (rates[:half], rates[half:]):
        mass = [1]
        for rate in side:
            mass = convolve(mass, (1-rate,rate))
        tails.append([sum(mass[j:]) for j in range(half+2)])
    joint = [a*b for a,b in zip(*tails)]
    return [joint[j]-joint[j+1] for j in range(half+1)]


def row_rate(shape, variables, pins, copies):
    a, j, k = variables
    banks = (pins[a],) if a in pins else range(len(shape))
    def rate(mask, v):
        return ((mask >> pins[v]) & 1) if v in pins else Fraction(mask.bit_count(),copies)
    return Fraction(sum(rate(shape[bank][0],j)*rate(shape[bank][1],k) for bank in banks),len(banks))


def coloring_tail(trials, p, shape, target, tolerance, pins):
    """Probability of an outlying sum in a fixed raw coloring, conditional on arbitrary exposed indices."""
    total = [1]
    for i in range(trials.count):
        rates = [row_rate(pair, coords, pins, trials.copies) for pair, coords in
                 zip(shape,trials.coordinates[p,i],strict=True)]
        total = convolve(total,lesser_distribution(rates))
    scale = trials.count*2*trials.model.half
    return sum(mass for j,mass in enumerate(total) if abs(Fraction(j,scale)-target) > tolerance)


def color_targets(trials):
    """Normalize empty rectangles to one description; every independent signed coloring is included."""
    nonempty = range(1,1 << trials.copies)
    choices = ((0,0),*product(nonempty, repeat=2))
    shapes = tuple(product(choices, repeat=trials.banks))
    rates = {shape: Fraction(sum(a.bit_count()*b.bit_count() for a,b in shape),
                             trials.banks*trials.copies**2) for shape in shapes}
    for coloring in product(shapes, repeat=2*trials.model.half):
        yield coloring, demand_price(tuple(rates[row] for row in coloring))/(2*trials.model.half)


class GlobalBankPotential:
    def __init__(self, trials, degree_cap, half_girth, maximum_set, contact_budget, tolerance):
        self.trials, self.degree_cap, self.tolerance = trials, degree_cap, Fraction(tolerance)
        self.colors = tuple(color_targets(trials))
        self.events = tuple(chain(trials.overload_events(degree_cap), trials.square_events(),
                                  trials.cycle_events(half_girth), trials.dense_events(maximum_set,contact_budget)))

    def bad_color_counts(self, pins):
        return {p: sum(coloring_tail(self.trials,p,color,target,self.tolerance,pins)
                       for color,target in self.colors) for p in self.trials.layout.stars}

    def value(self, pins):
        tail_cost = self.trials.count*sum(self.bad_color_counts(pins).values())
        return tail_cost+sum(e.weight*e.probability(pins) for e in self.events)

    def choose(self):
        pins = {v: 0 for v,size in enumerate(self.trials.sizes) if size == 1}
        initial = current = self.value(pins)
        for v,size in enumerate(self.trials.sizes):
            if v in pins:
                continue
            values = []
            for choice in range(size):
                pins[v] = choice
                values.append(self.value(pins))
            if sum(values) != size*current:
                raise ArithmeticError("conditional counts do not average to the current budget")
            pins[v] = min(range(size),key=values.__getitem__)
            current = values[pins[v]]
        return pins, initial, current

    def deletion_set(self, pins):
        if len(pins) != len(self.trials.sizes):
            raise ValueError("cleanup needs a fully specified table")
        marked = defaultdict(set)
        for p, count in self.bad_color_counts(pins).items():
            if count:
                marked["bad coloring"].update((p,i) for i in range(self.trials.count))
        for event in self.events:
            if event.kind != "degree charge" and event.probability(pins):
                marked[event.kind].add(event.pivots[0])
        for v,nodes in self.trials.at_site.items():
            occupancy = defaultdict(list)
            for node in nodes:
                a,j = self.trials.positions[node][v]
                occupancy[pins[a],pins[j]].append(node)
            for selected in occupancy.values():
                if len(selected) > self.degree_cap:
                    marked["overloaded site"].update(selected)
        removed = set().union(*marked.values())
        if len(removed) > self.value(pins):
            raise ArithmeticError("observed deletions exceed their certificate")
        return removed, marked


def rational_ceiling_power(n, exponent):
    """Smallest integer x with x^denominator >= n^numerator for a positive rational exponent."""
    power = Fraction(exponent)
    if n < 1 or power <= 0:
        raise ValueError("positive power and argument required")
    target = n**power.numerator
    lo, hi = 1, 1 << ((target.bit_length()+power.denominator-1)//power.denominator)
    while lo < hi:
        mid = (lo+hi)//2
        if mid**power.denominator < target:
            lo = mid+1
        else:
            hi = mid
    return lo


def deletion_bound(half, site_degree, component_degree, banks, copies, T, h, width, tau, cap):
    """Upper bounds on expected charged deletions divided by the total number of candidate pivots."""
    n, M = banks*copies, T*banks*copies
    power = 4*half*n+1-int(8*tau**2*M)
    price = Fraction(2)**power
    overload = Fraction(4*half*site_degree*T,cap)
    squares = Fraction(comb(2*half,2)*component_degree*M,banks**2)
    cycles = Fraction((4*half)**2 * sum((4*half*site_degree*T)**(j-1) for j in range(2,h+1)),copies)
    dense = Fraction()
    for t in range(2,width+1):
        ell = h*t//48+1
        box = Fraction(3*t*t*component_degree*M,ell*banks**2)
        dense += (2*half*component_degree*banks)**(2*t)*box**ell
    return price, overload, squares, cycles, Fraction(2*half,M)*dense


def sparse_scales(scale, base, exponent):
    if exponent is None:
        log_scale = max(1,(scale-1).bit_length())
        w = isqrt(log_scale-1)+1
        divisor = 1 << (4*w)
        banks = (scale+divisor-1)//divisor
        penalty = 16+10000*base.bit_length()
        return banks, 1 << w, max(2,scale >> (penalty*w))
    b = (1-exponent)/10
    return (rational_ceiling_power(scale,1-3*b), rational_ceiling_power(scale,b),
            rational_ceiling_power(scale,exponent))


def compile_sparse_banks(rows, exponent=Fraction(1,2), half=15, tau=Fraction(1,32768)):
    """Use a fixed logarithmic power, or None for the varying scale at square-root log-log girth."""
    exponent, tau = (None if exponent is None else Fraction(exponent)), Fraction(tau)
    if (exponent is not None and not 0 < exponent < 1) or not 0 < tau <= Fraction(1,4):
        raise ValueError("the width exponent must lie between zero and one, and the price tolerance at most 1/4")
    model = model_from_rows(rows,half)
    deg = Counter(abs(v) for _,a,b in model.rows for v in (a,b))
    D, H = max(deg.values()), max(map(len,model.by_component.values()))
    L = max(2,len(model.rows).bit_length())
    T = ceil((4*half+2)/tau**2)
    cap = ceil(32*(4*half)*D*T/tau)
    base = 2+(4*half)**2*(1+4*half*D*T)
    scale = L
    _, _, width = sparse_scales(L,base,exponent)
    while True:
        R, q, _ = sparse_scales(scale,base,exponent)
        h = 0
        while base**(4*(h+1)) <= q:
            h += 1
        if h >= 24 and sum(deletion_bound(half,D,H,R,q,T,h,width,tau,cap)) <= tau:
            break
        scale *= 2
    trials = BankTrials(model,R,q,T*R*q)
    potential = GlobalBankPotential(trials,cap,h,width,Fraction(h,16),tau)
    pins, initial, final = potential.choose()
    removed, _ = potential.deletion_set(pins)
    if initial > tau*len(trials.coordinates) or len(removed) > final:
        raise ArithmeticError("the sparse sampler exceeded its global budget")
    layout = trials.surviving_layout(pins,removed)
    return layout, layout.connected_rows(), h, width
