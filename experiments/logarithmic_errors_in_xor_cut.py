"""Recover, sample and score a printed XOR cut with a logarithmic number of unknown errors."""

from collections import defaultdict
from dataclasses import replace
from fractions import Fraction as F
from itertools import product
from random import SystemRandom

from consistent_xor_expander_cut import ObservedCutStage, group_observations, nonpositive_direction
from interior_selector_marginal import A
from known_parent_xor_gas import chart_factors
from passive_packet_perfect_sample import coin
from physical_xor_parent_law import decode_gate_body
from preparing_biased_sections_through_random_cluster_bonds import mincut


def signed_direction(count, edges):
    """Find the least integer j permitting a rational direction of Rayleigh quotient <= 4j/n."""
    laplacian = [[0]*count for _ in range(count)]
    for u, v, parity in edges:
        off = count if parity else -count
        laplacian[u][v] += off
        laplacian[v][u] += off
        laplacian[u][u] += count
        laplacian[v][v] += count

    def witness(j):
        matrix = [row.copy() for row in laplacian]
        for i in range(count):
            matrix[i][i] -= 4*j
        return nonpositive_direction(matrix)

    low, high = -1, len(edges)
    best = witness(high)
    while high-low > 1:
        j = (low+high)//2
        vector = witness(j)
        if vector is None:
            low = j
        else:
            high, best = j, vector
    return high, best


def rounded_cut(count, edges):
    _, vector = signed_direction(count, edges)
    return orientation(vector)


def orientation(vector):
    bits = tuple(int(x < 0) for x in vector)
    return tuple(v ^ bits[0] for v in bits)


def nearest_cut(count, edges):
    """Refine the rational rounding by fixing bad-edge endpoints and cutting the good graph."""
    lower, vector = signed_direction(count, edges)
    anchor = orientation(vector)
    good, bad = [], []
    for u, v, parity in edges:
        if anchor[u]^anchor[v]^parity:
            bad.append((u,v))
        else:
            good.append((u,v))
    best, distance = anchor, len(bad)
    if distance == lower:
        return best
    endpoints = sorted({v for edge in bad for v in edge})
    # Global reversal fixes the first endpoint without losing an optimum.
    for suffix in product((0,1), repeat=len(endpoints)-1):
        pins = dict(zip(endpoints,(0,*suffix)))
        violations = sum(pins[u] == pins[v] for u,v in bad)
        if violations >= distance:
            continue
        mask = mincut(count,good,pins)
        violations += sum(((mask >> u) ^ (mask >> v)) & 1 for u,v in good)
        if violations < distance:
            best = tuple(x ^ ((mask >> i) & 1) ^ (mask & 1) for i,x in enumerate(anchor))
            distance = violations
            if distance == lower:
                break
    return best


def vacancy_coefficients(edges, odds):
    """Multilinear coefficients of the parent boundary correction in vacancy indicators."""
    gamma = F(1, odds**2)-1
    coefficients = {frozenset(): F(1)}
    for u, v in edges:
        updated = defaultdict(F)
        for scope, value in coefficients.items():
            updated[scope] += value
            updated[scope | {u}] += gamma*value
            updated[scope | {v}] += gamma*value
            updated[scope | {u,v}] -= 2*gamma*value
        coefficients = {scope: value for scope, value in updated.items() if value}
    return coefficients


def corrected_gas_interval(gas, first_parent, coefficients, epsilon):
    """Enclose a signed sum of induced-host masses using the coefficient absolute sum."""
    norm = sum(map(abs,coefficients.values()))
    width = epsilon/(16*max(1,len(gas.host))*norm)
    lower = upper = F(0)
    for scope, coefficient in coefficients.items():
        graph = gas.host.difference(first_parent+i for i in scope)
        lo = hi = F(1)
        for _, _, a, z in chart_factors(gas,width,graph):
            lo *= a
            hi *= z
        if coefficient < 0:
            lo, hi = hi, lo
        lower += coefficient*lo
        upper += coefficient*hi
    return lower, upper


class CorruptedCutStage(ObservedCutStage):
    """Use the rounded cut for exact microscopic rejection and host deletion for scoring."""

    reference_gauge = staticmethod(nearest_cut)

    def __init__(self, source, observations):
        super().__init__(source, observations)
        h = self.anchors[1]
        corrected = {}
        for g in observations:
            u, v = self.reads[g]
            corrected[g] = self.base.groups[g].table[2*h[u]+h[v]]
        self.bad_groups = tuple(g for g in sorted(observations) if corrected[g] != observations[g])
        self.bad_edges = tuple(self.reads[g] for g in self.bad_groups)
        self.corrected_observations = corrected
        repeats = sum(len(self.base.positions[g])//21 for g in self.bad_groups)
        self.transport_bound = F(A+1,A)**(9*repeats)

    def transport(self, parents, completion):
        """Flip the differing outputs in either direction and return the exact new/old mass ratio."""
        tau, work, colors = completion
        changed = list(work)
        numerator = denominator = 1
        for g in self.bad_groups:
            group = self.parent_group(g,parents)
            original = work[g]
            changed[g] = (1-original[0], *original[1:])
            before = group.controls(tau,original)
            after = group.controls(tau,changed[g])
            for j, slot in self.base.positions[g]:
                if before[slot] != after[slot]:
                    start = j*(self.base.spacer+1)
                    left, right = colors[start:start+2]
                    numerator *= A + int(left == after[slot]*right)
                    denominator *= A + int(left == before[slot]*right)
        return (tau, tuple(changed), colors), F(numerator,denominator)

    def prepare_full_sampler(self):
        reference = ObservedCutStage(self.source,self.corrected_observations)
        draw_reference = reference.prepare_full_sampler()
        if not self.bad_groups:
            return draw_reference

        def draw(rng=None):
            rng = SystemRandom() if rng is None else rng
            while True:
                parents, completion = draw_reference(rng)
                converted, ratio = self.transport(parents,completion)
                if coin(ratio/self.transport_bound,rng):
                    return parents, converted
        return draw

    def prepare_sampler(self):
        full = self.prepare_full_sampler()
        return lambda rng=None: full(rng)[0]

    def count_interval(self, epsilon):
        epsilon = F(epsilon)
        if not 0 < epsilon <= 1:
            raise ValueError("relative accuracy must be in (0,1]")
        if not self.bad_groups:
            return super().count_interval(epsilon)
        discarded = F(1, 1 << self.count)/self.odds**(2*len(self.bad_edges))
        if epsilon <= 4*discarded:
            total = self.exact_count()
            return total,total
        correction = vacancy_coefficients(self.bad_edges,self.odds)
        lower = upper = F(0)
        for i, prefactor in enumerate(self.prefactors):
            coefficients = correction if i else {frozenset():F(1)}
            lo, hi = corrected_gas_interval(self.gas(i),self.first_parent,coefficients,epsilon)
            lower += prefactor*lo
            upper += prefactor*hi
        return self.scale*lower*(1-discarded), self.scale*upper


def from_corrupted_cut_clauses(clauses, spacer, demand_after, output_pins, demand_step=None):
    """Read all observations by printed output name; no error list or clean gauge is supplied."""
    body = decode_gate_body(clauses,spacer,demand_after,demand_step=demand_step)
    return replace(body,stage=CorruptedCutStage(body.stage,group_observations(body,output_pins)))
