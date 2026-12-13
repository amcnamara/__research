"""Compare an unweighted bipartite count to a binary power at one unobserved pair."""

from dataclasses import dataclass
from fractions import Fraction as F
from math import ceil

import networkx as nx

from check_few_field_draws_from_original_numbered_sat_stars import physical_pins
from planar_independent_sets_in_named_buffered_sat_reference_words import independent_set_print, triangle_rich_cubic
from two_unmeasured_sat_names_in_a_parsimonious_prism import GuardedPrism


def split_sources(g, bounded):
    """Return source count and the binary services. A sign of one complements that input."""
    positions = {}
    links = []
    size = 0
    for v in g:
        neighbors = list(g[v])
        k = len(neighbors)
        if bounded and k > 3:
            for j, u in enumerate(neighbors):
                positions[v, u] = size+j
                links.append((size+j, size+(j+1) % k, 1))
            size += k
        else:
            for u in neighbors:
                positions[v, u] = size
            size += 1
    links.extend((positions[u, v], positions[v, u], 0) for u, v in g.edges)
    return size, links


@dataclass
class Comparison:
    job: GuardedPrism
    sources: int
    services: int
    equality_services: int

    @property
    def base(self):
        return 3**self.job.spare


def comparison(graph, copies, power, *, side=None, bounded=True, allow_nonbipartite=False):
    """The optional unrestricted NAND control keeps the old endpoint but drops the order promise."""
    if allow_nonbipartite and bounded:
        raise ValueError("the unrestricted control uses source chains without directed cycles")
    if (graph.is_directed() or graph.is_multigraph() or nx.number_of_selfloops(graph) or
            (not allow_nonbipartite and not nx.is_bipartite(graph)) or
            not graph or copies < 1 or not 1 <= power <= copies*len(graph)):
        raise ValueError("expected a nonempty bipartite graph and a realizable threshold")
    g = nx.disjoint_union_all([graph]*copies)
    n, services = split_sources(g, bounded)
    # A long chain of equal A indicators can replace an unbounded occurrence
    # without using any directed cycle. Keep those equalities on the active shore.
    degrees = [0]*n
    for u, v, _ in services:
        degrees[u] += 1
        degrees[v] += 1
    lengths = [max(1, d-2) for d in degrees]
    count = sum(lengths)
    used = count+len(services)
    minimum = max(4, 2*((used+5)//6))
    side = minimum if side is None else side
    if side < minimum or side % 2:
        raise ValueError("insufficient even prism side")
    prism = nx.circular_ladder_graph(side)
    edges = list(prism.edges())
    color = nx.bipartite.color(prism)

    def start(j, other=False):
        return len(prism)+12*j+5*(1 ^ color[edges[j][0]] ^ int(other))

    checks, taps, tokens = [], [], []
    for j in range(count):
        # The other half has a frozen zero on C. Both shores therefore have exactly A or B.
        checks.append((start(j)+6, start(j, True)+6, 0))
    cursor = 0
    for length in lengths:
        positions = []
        for j in range(cursor, cursor+length):
            a = start(j)
            row = [(a+2, 0), (a+3, 1), (a+4, 1)]
            if j > cursor:
                x, left = positions.pop()
                y, right = row.pop()
                checks.append((x, y, left ^ right))
            positions.extend(row)
        cursor += length
        assert len(positions) == length+2
        taps.append(positions[0])
        tokens.append(positions)
    # Leave exactly power free components of the reverse binary variables.
    for j in range(power, count):
        checks.append((start(j-1, True)+3, start(j, True)+4, 0))
    for j, (x, y, direction) in enumerate(services, count):
        # Reverse service has only A. Active half forbids x=y=1, or x=1,y=0.
        checks.append((start(j, True)+5, start(j, True)+6, 0))
        for u, slot, bit in ((x, 5, 0), (y, 3 if direction else 6, direction)):
            source, sign = tokens[u].pop()
            checks.append((source, start(j)+slot, sign ^ bit))
    assert 2*len(checks) == len({v for a, b, _ in checks for v in (a, b)})
    job = GuardedPrism(None, prism, tuple(checks), tuple(taps), count, 3*side-used,
                       (0, 1 ^ color[0]))
    return Comparison(job, count, len(services), sum(h for _, _, h in services))


def numbered(cmp, rng, decorated, seed=17398, *, packed=False):
    """The default materializes the registered original clauses."""
    rich, _ = triangle_rich_cubic(cmp.job.prism)
    case = independent_set_print(rich, decorated, repeats=1 if packed else None, seed=seed)
    pins = physical_pins(case, case.frame(0, rng))
    obs, pair = cmp.job.physical(case)
    return case.native.printed, pins, obs, pair


def schedule(n, relative, failure, slack):
    """slack is a positive lower bound for 1/2 minus the pair oracle's TV error."""
    relative, failure, slack = map(F, (relative, failure, slack))
    if n < 1 or not (0 < relative < 1 and 0 < failure < 1 and 0 < slack <= F(1, 2)):
        raise ValueError("invalid target accuracies")
    b = 1
    while F(1, 2**b) > slack/4:
        b += 1
    copies = ceil(8*(b+1)/relative)
    thresholds = copies*n
    # A single oracle bit has advantage at least slack/2 away from the middle band.
    trials = ceil(2*(ceil(thresholds/failure).bit_length()+1)/(slack*slack))
    return b, copies, trials | 1


def recover(n, copies, answer):
    """Use only integer operations, allowing arbitrary decisions inside the middle band."""
    j = max((power for power in range(1, n*copies+1) if answer(power)), default=0)
    # Round 2**(j/copies) down on the grid of spacing 1/copies.
    lo, hi = copies, (copies << n)+1
    goal = (copies**copies) << j
    while hi-lo > 1:
        mid = (hi+lo)//2
        if mid**copies <= goal:
            lo = mid
        else:
            hi = mid
    return F(lo, copies)


def approximate_bipartite(graph, pair_sampler, relative, failure, slack, rng,
                          *, decorated=False, bounded=True):
    """Randomized reduction with fresh draws of the two bits on each threshold input."""
    if not graph:
        return F(1)
    n = len(graph)
    b, copies, trials = schedule(n, relative, failure, slack)
    start = comparison(graph, copies, 1, bounded=bounded)
    side = max(len(start.job.prism)//2, 2*b)

    def answer(power):
        cmp = comparison(graph, copies, power, side=side, bounded=bounded)
        data = numbered(cmp, rng, decorated)
        hits = 0
        for _ in range(trials):
            u, v = pair_sampler(*data)
            hits += u ^ v
        return hits*2 > trials

    return recover(n, copies, answer)
