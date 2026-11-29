"""Condition the common guard in its physical order and price long guard contacts after cell recovery."""

from fractions import Fraction

from sampling_the_full_weighted_guard_cover import (
    GuardSampler, Table, elimination_profile, factor_graph, recover_cells, scatter)


def pin_table(table, fixed, values):
    remaining = tuple(v for v in table.sites if v not in fixed)
    if remaining==table.sites:
        return table
    pinned = sum(((values>>v)&1)<<j for j,v in enumerate(table.sites) if v in fixed)
    places = tuple(table.sites.index(v) for v in remaining)
    return Table(remaining,tuple(table.weights[pinned|scatter(places,x)] for x in range(1<<len(remaining))))


def sparse_order(graph, last):
    """Prefer the fewest missing neighbor edges; leave the named guard probes last."""
    work = {v:set(row) for v,row in graph.items()}
    groups = (set(work)-last,set(last))
    order = []
    for group in groups:
        while group:
            def price(u):
                adj = work[u]
                missing_twice = sum(len(adj-work[y])-1 for y in adj)
                return missing_twice,len(adj),u
            v = min(group,key=price)
            group.remove(v)
            adj = work.pop(v)
            for u in adj:
                work[u].discard(v)
                work[u].update(adj-{u})
            order.append(v)
    return tuple(order)


class GuardFiber:
    """Positive native tables after fixing guard bits; optional unpinned probes use the same labels."""

    def __init__(self, native, guard_word, *, free=0):
        self.original = native
        self.beta,self.ceiling = native.beta,native.ceiling
        self.factors,self.contacts = native.factors,native.contacts
        self.guard_sites = tuple(v-1 for v in native.parent.copies[native.parent.variables+1])
        if any(type(x) is not int or not 0<=x<1<<len(self.guard_sites) for x in (guard_word,free)):
            raise ValueError("one binary coordinate is required per guard emission")
        self.probes = {v for j,v in enumerate(self.guard_sites) if (free>>j)&1}
        fixed = set(self.guard_sites)-self.probes
        self.pinned_mask = sum(1<<v for v in fixed)
        self.pinned_word = scatter(self.guard_sites,guard_word&~free)
        self.tables = [pin_table(tab,fixed,self.pinned_word) for tab in native.tables]
        self.graph = factor_graph(tab.sites for tab in self.tables)
        if set(self.graph)!=set(native.graph)-fixed:
            raise ArithmeticError("a free binary register disappeared")

    def complete(self, outer, rng):
        return self.original.complete(outer|self.pinned_word,rng)

    def atom_integer(self, word, choices):
        a = self.original.atom_integer(word,choices)
        return a if (word&self.pinned_mask)==self.pinned_word else 0

    def sampler(self, cells=None, *, digits=28, order=None):
        if order is not None:
            return GuardSampler(self,order=order,digits=digits)
        if cells is None:
            parent = self.original.parent
            cells = recover_cells(parent.original,parent.variables)
        ordered = tuple(sorted(self.graph,key=lambda u:(u in self.probes,cells.emitted(u),u)))
        greedy = sparse_order(self.graph,self.probes)
        order = min((greedy,ordered),key=lambda s:elimination_profile(self.graph,s))
        return GuardSampler(self,order=order,digits=digits)


def integrated_guard_wire(beta,weight=1):
    """Scaled table on the ordered start and end. The helper's three choices are included."""
    if type(beta) is not int or beta<0 or type(weight) is not int or weight<1:
        raise ValueError("nonnegative integer beta and a positive integer wire weight are required")
    s = 1<<(beta*weight)
    return ((s*s+s+1,s*s+2*s),(2*s+1,s*s+s+1))


def separated_pairs(cells,left,distance,batches=range(4)):
    """Choose consecutive emitted guard pairs crossing a cell cut, separated along the cell cycle."""
    t = cells.count
    left = set(left)
    if type(distance) is not int or distance<1 or not left<=set(range(t)):
        raise ValueError("invalid cell subset or separation")
    batch_count = len(cells.clauses)//(2*t)
    batches = tuple(batches)
    if any(j<0 or j>=batch_count for j in batches):
        raise ValueError("unknown guard batch")
    best = ()
    for j in batches:
        taken = []
        blocked = set()
        blocked_positions = set()
        for i in range(t):
            a = (j*t+i)*2
            u,v = cells.clauses[a:a+2]
            delta = abs(u-v)
            if ((u in left)==(v in left) or min(delta,t-delta)<distance or i in blocked_positions
                    or u in blocked or v in blocked):
                continue
            taken.append((a,a+1))
            blocked_positions.update((i-1,i,i+1))
            for c in (u,v):
                blocked.update((c+k)%t for k in range(1-distance,distance))
        if len(taken)>len(best):
            best = tuple(taken)
    # These are clause guard numbers. The variable-check guards occupy the first positions.
    n = len(cells.variables)
    return tuple((n+a,n+b) for a,b in best)


def guard_marginal_constants(beta=256):
    """An explicit minor bound, interval contraction, and a sufficient integer separation."""
    if type(beta) is not int or beta<1:
        raise ValueError("a positive integer inverse temperature is required")
    d = Fraction(1,1<<beta)
    v = d**8
    alpha = (v*(2+v)/(1+2*v))**4
    delta = d**6*(1-d**2)**4/(9*36*144)
    # e^(-alpha*r) <= 2^(-alpha*r), and the log likelihood telescope uses at most
    # four such errors per selected guard pair before normalization.
    inverse = 32/(delta*d*d)
    bits = (inverse.numerator-1).bit_length()-(inverse.denominator.bit_length()-1)
    radius = (bits+1)*alpha.denominator//alpha.numerator+2
    return alpha,delta,radius
