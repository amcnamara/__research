"""Check frustrated XOR observations against exact cuts, integer microscopic weights and deleted hosts."""

from copy import copy
from fractions import Fraction as F
from itertools import product
from math import prod
from random import Random
from unittest.mock import patch

from check_consistent_xor_expander_cut import partition_support
from check_physical_gate_graph import body_fixture, holds
from check_physical_xor_parent_law import native_coefficient
from check_xor_output_pin_resets import contiguous_fixture, trace_and_color_probability
from consistent_xor_expander_cut import ObservedCutStage, nonpositive_direction
from interior_selector_marginal import W
from known_parent_xor_gas import BITS
from logarithmic_errors_in_xor_cut import (CorruptedCutStage, corrected_gas_interval, from_corrupted_cut_clauses,
                                            nearest_cut, rounded_cut, signed_direction, vacancy_coefficients)
from passive_packet_perfect_sample import weighted_index
from sampler_cut_mixtures import mgg_edges
from xor_output_pin_resets import PinnedOutputStage


def decoding():
    rng = Random(488)
    matrices = signings = nonoptimal = 0
    for _ in range(320):
        n = rng.randrange(2,8)
        a = [[0]*n for _ in range(n)]
        for i in range(n):
            for j in range(i,n):
                a[i][j] = a[j][i] = rng.randrange(-7,9)
        v = nonpositive_direction([row.copy() for row in a])
        if v is not None:
            assert any(v) and sum(a[i][j]*v[i]*v[j] for i,j in product(range(n),repeat=2)) <= 0
        matrices += 1
    for side in (2,3):
        n = side**2
        edges = mgg_edges(side)
        all_bits = tuple(product(BITS,repeat=n))
        signs = (product(BITS,repeat=len(edges)) if side == 2 else
                 (tuple(rng.randrange(2) for _ in edges) for _ in range(64)))
        for z in signs:
            signed = [(u,v,x) for (u,v),x in zip(edges,z)]
            k = min(sum(h[u]^h[v]^x for u,v,x in signed) for h in all_bits)
            j,v = signed_direction(n,signed)
            energy = sum((v[u]-(1-2*x)*v[w])**2 for u,w,x in signed)
            assert 0 <= j <= k and n*energy <= 4*j*sum(x*x for x in v)
            h = rounded_cut(n,signed)
            d = sum(h[u]^h[w]^x for u,w,x in signed)
            assert k <= d <= 54*k
            exact = nearest_cut(n,signed)
            assert sum(exact[u]^exact[w]^x for u,w,x in signed)==k
            nonoptimal += d>k
            signings += 1
    # On each selected row of this prime square, one whole horizontal cycle has odd observed parity.
    side = 7
    edges = mgg_edges(side)
    shifts = {}
    for i in range(5):
        start = i
        target = ((2*i+1) % side)*side + i
        if start == target:
            target = ((2*i) % side)*side + i
        shifts[i] = edges.index((start,target))
    signed = [(u,v,int(j in shifts.values())) for j,(u,v) in enumerate(edges)]
    h = rounded_cut(side**2,signed)
    assert 5 <= sum(h[u]^h[v]^x for u,v,x in signed) <= 54*5
    exact = nearest_cut(side**2,signed)
    assert sum(exact[u]^exact[v]^x for u,v,x in signed)==5
    assert nonoptimal
    return matrices,signings,nonoptimal


def polynomial_checks():
    cases = 0
    graphs = ([(0,1)],[(0,1),(0,1)],[(0,1),(1,2),(0,2)],[(0,1),(0,2),(1,2),(2,3),(3,0)])
    for odds in (F(7,8),F(2,5),F(1, 1 << 95)):
        for edges in graphs:
            n = 1+max(max(e) for e in edges)
            coeffs = vacancy_coefficients(edges,odds)
            assert sum(map(abs,coeffs.values())) <= (1+4*(odds**-2-1))**len(edges)
            for mask in range(1<<n):
                occupied = {i for i in range(n) if mask>>i & 1}
                degree = sum((u in occupied) != (v in occupied) for u,v in edges)
                assert sum(c for a,c in coeffs.items() if not a & occupied) == odds**(-2*degree)
                cases += 1
    return cases


def marked_frustrated():
    source = contiguous_fixture(2)
    groups = [i for i,g in enumerate(source.base.groups) if g.kind=="copy"]
    pins = dict(zip(groups,(0,1)))
    stage = CorruptedCutStage(source,pins)
    assert len(stage.bad_groups)==1
    coeffs = vacancy_coefficients(stage.bad_edges,stage.odds)
    checked = 0
    for selector in BITS:
        for marks in ((),(0,),(1,),(len(stage.base.letters)-1,),(0,1)):
            for h in product(BITS,repeat=2):
                fixed = copy(stage)
                fixed.pins, fixed.free = dict(enumerate(h)),frozenset()
                expected = native_coefficient(fixed,(selector,),set(marks))
                result = F(0)
                for i, anchor in enumerate(stage.anchors):
                    if int(i!=0)!=selector:
                        continue
                    changed = {v for v,x in enumerate(h) if x != anchor[v]}
                    support = {stage.first_parent+v for v in changed} | {stage.base.n+j for j in marks}
                    if stage.canonical_parents(i,support) != h:
                        continue
                    correction = (sum(c for a,c in coeffs.items() if not a & changed) if i else 1)
                    result += stage.prefactors[i]*correction*prod(stage.activity(i,c) for c in partition_support(stage,support))
                assert result*stage.scale*(3*W)**len(stage.base.letters)==expected
                checked += 1
    return checked


class RestrictedMassOracle:
    """Independent small induced-host masses with deliberate interval slack at each deletion."""
    def __init__(self, weights):
        self.weights = weights
        self.host = frozenset().union(*weights)
        self.calls = 0

    def mass(self, graph):
        return sum(w for subset,w in self.weights.items() if subset <= graph)

    def bounds(self,graph,v,width):
        self.calls += 1
        value = F(self.mass(graph),self.mass(graph-{v}))
        gain = 1+width/4
        return value/gain,value*gain


def deleted_hosts():
    source = contiguous_fixture(2)
    stage = CorruptedCutStage(source,{2:0,3:1})
    vertices = (stage.base.n,stage.base.n+2,stage.first_parent,stage.first_parent+1)
    count = 0
    for i in (1,2):
        weights = {}
        for mask in range(1<<len(vertices)):
            s = frozenset(v for j,v in enumerate(vertices) if mask>>j&1)
            weights[s] = prod(stage.activity(i,c) for c in partition_support(stage,s))
        gas = RestrictedMassOracle(weights)
        for odds in (stage.odds,F(1,8),F(1,1<<95)):
            coeffs = vacancy_coefficients(stage.bad_edges,odds)
            true = sum(w*odds**(-2*int((stage.first_parent in s)!=(stage.first_parent+1 in s)))
                       for s,w in weights.items())
            for eps in (F(1,2),F(1,1000)):
                lo,hi = corrected_gas_interval(gas,stage.first_parent,coeffs,eps)
                assert 0 < lo <= true <= hi <= (1+eps)*lo
                count += 1
        assert gas.calls>=count
    return count


def microscopic_transport():
    rng = Random(531)
    edges = mgg_edges(2)
    rows, outputs, _ = body_fixture(4,edges,None,2,1,7339)
    bits = (0,0,0,0,1,1,1,1)
    observations = dict(zip(outputs,bits))
    body = from_corrupted_cut_clauses(rows,3,len(rows)//2,observations,demand_step=1)
    stage = body.stage
    reference = ObservedCutStage(stage.source,stage.corrected_observations)
    assert len(stage.bad_groups)>0
    ring = stage.base
    checks = literal = 0
    for case in range(26):
        h = tuple(rng.randrange(2) for _ in range(stage.count))
        tau = tuple(rng.randrange(2) if case>=2 else 0 for _ in range(ring.n))
        work = [rng.choice(g.words) for g in reference.base.groups]
        if case<2:
            for g in stage.bad_groups:
                work[g] = (work[g][0],1,1,1,1)
        colors = [rng.randrange(3) for _ in range((1+ring.spacer)*len(ring.letters))]
        if case<2:
            for g in stage.bad_groups:
                group = reference.parent_group(g,h)
                before = group.controls(tau,work[g])
                after = group.controls(tau,(1-work[g][0],*work[g][1:]))
                for j,k in ring.positions[g]:
                    if before[k]!=after[k]:
                        start = (ring.spacer+1)*j
                        preferred = after[k] if case==0 else before[k]
                        colors[start:start+2] = (preferred,1)
        start = (tau,tuple(work),tuple(colors))
        end,ratio = stage.transport(h,start)
        old = reference.atom_weight(h,start)
        new = stage.atom_weight(h,end)
        assert old>0 and new>0 and F(new,old)==ratio
        assert stage.transport(h,end)==(start,1/ratio)
        assert 1/stage.transport_bound <= ratio <= stage.transport_bound
        if case<2:
            assert ratio == (stage.transport_bound if case==0 else 1/stage.transport_bound)
        if case<3:
            before,_ = body.named_draw(h,start)
            after,_ = body.named_draw(h,end)
            changed = sum(holds(row,before)!=holds(row,after) for row in rows)
            if case<2:
                assert changed==18*len(stage.bad_groups)
            assert {v for v in before if before[v]!=after[v]} == {body.work_ids[g][0] for g in stage.bad_groups}
            literal += len(rows)
        checks += 1
    return checks,literal,len(stage.bad_groups)


def complete_draws():
    rng = Random(1427)
    source = contiguous_fixture(2)
    stage = CorruptedCutStage(source,{2:0,3:1})
    direct = PinnedOutputStage(source,{2:0,3:1}).exact_count()
    assert stage.count_interval(F(1,4))==(direct,direct)
    reference = ObservedCutStage(source,stage.corrected_observations)
    words = tuple(product(BITS,repeat=2))
    weights = tuple(reference.fixed_parents(h).exact_count() for h in words)
    draws = {h:reference.fixed_parents(h).prepare_sampler() for h in words}

    def reference_draw(rng):
        h = words[weighted_index(weights,rng)]
        return h,draws[h](rng)
    # The unmodified short-repeat control has high-temperature parents. Supply their exact finite oracle.
    with patch.object(ObservedCutStage,"prepare_full_sampler",return_value=reference_draw):
        draw = stage.prepare_full_sampler()
        for _ in range(12):
            h,completion = draw(rng)
            assert (completion[1][2][0],completion[1][3][0])==(0,1)
            trace,conditional = trace_and_color_probability(stage.fixed_parents(h),completion)
            assert F(stage.atom_weight(h,completion),direct)==F(trace,direct)*conditional
    assert 1/stage.transport_bound <= F(direct,sum(weights)) <= stage.transport_bound
    return 12


if __name__=="__main__":
    print("%d rational inertia tests and %d exhaustive-optimum signings, including %d nonoptimal rounded words." % decoding(),flush=True)
    print("%d exact vacancy polynomial values." % polynomial_checks(),flush=True)
    print("%d independently contracted frustrated microscopic coefficients." % marked_frustrated(),flush=True)
    print("%d signed deleted-host intervals, including odds 2^-95." % deleted_hosts(),flush=True)
    print("%d full bijections, %d printed truth checks and %d residual outputs in the sharp-envelope fixture." % microscopic_transport(),flush=True)
    print("%d accepted original microscopic draws on inconsistent parallel outputs." % complete_draws())
