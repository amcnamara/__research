"""Exact magnitude, source and printed-word draws on the rank-one Walsh family."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import cache
from itertools import combinations, product
from math import comb, prod
from random import SystemRandom

from bounded_activity_chart_choice import partition_bounds
from heat_bath_at_biased_equality_junctions import bernoulli
from parity_scores_at_five_row_junctions import COLD, thermal_table
from recovering_signed_five_row_paths import recover_printed_junctions
from winding_at_signed_five_row_junctions import complete_source_word


TOP = (16, 16)
COUNTS = tuple((1 if j == 0 else 2)*comb(32, 16-j) for j in range(17))
PROPOSAL_SCALE = 1 << 32


def sign(v):
    return 1 if v > 0 else -1


def paired_port_slices(clauses):
    """Recover two signed 32-by-32 slices per edge and certify the lower cancellations."""
    degree = Counter(abs(v) for row in clauses for v in row)
    if not degree or set(degree.values()) != {384, 1024}:
        raise ValueError("expected core occurrence 384 and edge-port occurrence 1024")
    slices = defaultdict(list)
    for row in clauses:
        if len(row) != 3 or len(set(map(abs, row))) != 3 or 0 in row:
            raise ValueError("expected proper source triples")
        core = [v for v in row if degree[abs(v)] == 384]
        if len(core) != 2:
            raise ValueError("each row must cross two cores and one port")
        port = next(v for v in row if degree[abs(v)] == 1024)
        slices[abs(port)].append((*core, port))
    paired = defaultdict(list)
    for port, rows in slices.items():
        sites = {abs(z) for x,y,_ in rows for z in (x,y)}
        root = min(sites)
        other = {abs(y if abs(x) == root else x) for x,y,_ in rows if root in (abs(x),abs(y))}
        left, right = sorted((tuple(sorted(sites-other)), tuple(sorted(other))))
        if len(left) != 32 or len(right) != 32:
            raise ValueError("the port has no complete 32-by-32 bipartition")
        shore = set(left)
        entries = {}
        for x, y, p in rows:
            if abs(x) not in shore:
                x, y = y, x
            entries[abs(x), abs(y)] = sign(x*y*p)
        if set(entries) != set(product(left, right)):
            raise ValueError("incomplete or duplicated port slice")
        matrix = tuple(tuple(entries[x,y] for y in right) for x in left)
        paired[left,right].append((port,matrix))

    blocks = sorted({block for edge in paired for block in edge})
    if sum(map(len, blocks)) != len({v for v,k in degree.items() if k == 384}):
        raise ValueError("the recovered core blocks overlap")
    ix = {block: j for j,block in enumerate(blocks)}
    edges = []
    for (left, right), ports in sorted(paired.items()):
        if len(ports) != 2:
            raise ValueError("each base edge needs two ports")
        (p,matrix),(q,other) = sorted(ports)
        orientation = matrix[0][0]*other[0][0]
        if any(b != orientation*a for first,second in zip(matrix,other)
               for a,b in zip(first,second)):
            raise ValueError("the paired cubic port slices disagree")
        lower = Counter()
        for port in (p,q):
            for row in slices[port]:
                for v in row:
                    lower[abs(v)] += sign(v)
                for u,v in combinations(row,2):
                    lower[tuple(sorted((abs(u),abs(v))))] += sign(u*v)
        if any(lower.values()):
            raise ValueError("the literal field and pair terms must cancel")
        edges.append((ix[left], ix[right], p, orientation*q, matrix))
    return blocks, edges


def source_blocks(clauses):
    """Recover the aligned rank-one cubic from the literal triples."""
    blocks, slices = paired_port_slices(clauses)
    orientations = {}
    edges = []
    for u,v,p,q,matrix in slices:
        base = matrix[0][0]
        lx = tuple(row[0]*base for row in matrix)
        ry = tuple(a*base for a in matrix[0])
        if any(a != base*i*j for row,i in zip(matrix,lx) for a,j in zip(row,ry)):
            raise ValueError("port has a negative sign rectangle")
        for vertex,frame in ((u,lx),(v,ry)):
            if orientations.setdefault(vertex,frame) != frame:
                raise ValueError("incident port slices have inconsistent core orientations")
        edges.append((u,v,base*p,base*q))
    signed = [tuple(x*g for x,g in zip(block,orientations[i])) for i,block in enumerate(blocks)]
    return signed, edges


@cache
def edge_kernel(ratio, i, j):
    return ratio**(256-i*j)*(1+ratio**(i*j))**2


def first_pair_proposal(rng):
    index = rng.randrange(PROPOSAL_SCALE+288)
    return TOP if index < PROPOSAL_SCALE else divmod(index-PROPOSAL_SCALE,17)


def relative_pair_mass(ratio, pair, left, right):
    """Conditional pair weight divided by the weight of the saturated pair."""
    i,j = pair
    mass = F(COUNTS[i]*COUNTS[j],4)*edge_kernel(ratio,i,j)/edge_kernel(ratio,16,16)
    for label, outside in ((i,left), (j,right)):
        if label != 16:
            mass *= prod(edge_kernel(ratio,label,k)/edge_kernel(ratio,16,k) for k in outside)
    return mass


def finish_pair(ratio, proposal, left, right, rng):
    while proposal != TOP:
        # At cold strength the rejection is usually certified by the first limb.
        scale = 1
        if ratio <= F(1, 256):
            scale = 1 << 32
            if rng.getrandbits(32):
                proposal = first_pair_proposal(rng)
                continue
        probability = scale*PROPOSAL_SCALE*relative_pair_mass(ratio,proposal,left,right)
        if bernoulli(probability, rng):
            return proposal
        proposal = first_pair_proposal(rng)
    return TOP


def port_error(ratio, magnitude_product, rng):
    if not magnitude_product:
        return rng.randrange(2)
    scale = 1
    if ratio <= F(1, 1 << 32):
        if rng.getrandbits(32):
            return 0
        scale = 1 << 32
    small = ratio**magnitude_product
    return int(bernoulli(scale*small/(1+small), rng))


class RankOneWalshLaw:
    def __init__(self, clauses, decorated=False):
        self.clauses = tuple(tuple(row) for row in clauses)
        self.decorated = decorated
        self.output_coordinates = None
        self.blocks, self.edges = source_blocks(self.clauses)
        self.neighbors = [set() for _ in self.blocks]
        for u,v,_,_ in self.edges:
            self.neighbors[u].add(v)
            self.neighbors[v].add(u)
        if any(len(ns) != 6 for ns in self.neighbors):
            raise ValueError("expected a six-regular base")
        h0,h1,h2,h3 = thermal_table(decorated,COLD)
        self.base = h1**3*h3
        self.ratio = h0*h2**3/self.base
        if not 0 < self.ratio < F(1, 1 << 248):
            raise ValueError("pair envelope requires the cold native coefficients")

    @classmethod
    def from_printed(cls, printed):
        clauses,decorated,coordinates = recover_printed_junctions(printed)
        law = cls(clauses,decorated)
        law.output_coordinates = coordinates
        return law

    def draw_magnitudes(self, rng):
        demand = set(range(len(self.blocks)))
        stack = []
        while demand:
            u,v,_,_ = rng.choice(self.edges)
            if u not in demand and v not in demand:
                continue
            proposal = first_pair_proposal(rng)
            stack.append((u,v,proposal))
            demand.difference_update((u,v))
            if proposal != TOP:
                demand.update(self.neighbors[u]-{v}, self.neighbors[v]-{u})
        result = {}
        for u,v,proposal in reversed(stack):
            if proposal != TOP:
                left = [result[x] for x in self.neighbors[u] if x != v]
                right = [result[x] for x in self.neighbors[v] if x != u]
                proposal = finish_pair(self.ratio,proposal,left,right,rng)
            result[u], result[v] = proposal
        return tuple(result[i] for i in range(len(self.blocks)))

    def draw_sources(self, rng=None):
        rng = SystemRandom() if rng is None else rng
        magnitudes = self.draw_magnitudes(rng)
        phases = []
        word = {}
        for block, k in zip(self.blocks, magnitudes):
            phase = (-1 if k and rng.randrange(2) else 1)
            phases.append(phase)
            minority = set(rng.sample(range(32), 16-k))
            for i,v in enumerate(block):
                word[abs(v)] = int(sign(v)*phase*(-1 if i in minority else 1) < 0)
        for u,v,p,q in self.edges:
            for port in (p,q):
                spin = -phases[u]*phases[v]*sign(port)
                word[abs(port)] = int(spin < 0) ^ port_error(
                    self.ratio, magnitudes[u]*magnitudes[v], rng)
        return word

    def sample_exact(self, rng=None):
        rng = SystemRandom() if rng is None else rng
        word = complete_source_word(self.clauses,self.decorated,COLD,self.draw_sources(rng),rng)
        if self.output_coordinates is None:
            return word
        return {abs(v):word[i] ^ (v<0) for i,v in self.output_coordinates.items()}

    def component_activity(self, component):
        vertices = sorted(component)
        edges = {(min(x,y), max(x,y)) for x in vertices for y in self.neighbors[x]}
        top = edge_kernel(self.ratio,16,16)
        total = F(0)
        for state in product(range(16), repeat=len(vertices)):
            table = dict(zip(vertices, state))
            weight = prod(F(COUNTS[j],2) for j in state)
            total += weight*prod(edge_kernel(self.ratio,table.get(x,16),table.get(y,16))/top
                                 for x,y in edges)
        return total

    def partition_factors(self, epsilon):
        """Return rational (base, exponent) factors and a relative bracket for their multiplier."""
        epsilon = F(epsilon)
        if not 0 < epsilon <= 1:
            raise ValueError("expected a positive relative tolerance at most one")
        n, s = len(self.blocks), len(self.clauses)
        factors = ((2,s+1+n), (self.base,s//4),
                   (edge_kernel(self.ratio,16,16),len(self.edges)))
        # The sum over each possible defect support is bounded independently.
        if F(n,1 << 20000) <= epsilon/2:
            return factors, (F(1),1+F(epsilon))
        budget = 0
        while 4*n*F(1,1 << (26+14*budget)) > epsilon:
            budget += 1
        return factors, partition_bounds(self.neighbors,self.component_activity,budget)
