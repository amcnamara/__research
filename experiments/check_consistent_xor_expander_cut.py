"""Replay gauge, physical coefficient, majority and complete-atom tests for observed XOR cuts."""

from collections import Counter
from contextlib import ExitStack, contextmanager
from copy import copy
from fractions import Fraction as F
from itertools import product
from math import prod
from random import Random
from unittest.mock import patch

from check_physical_gate_graph import body_fixture, holds
from check_physical_xor_parent_law import example, native_coefficient
from check_xor_output_pin_resets import contiguous_fixture, trace_and_color_probability
from consistent_xor_expander_cut import ObservedCutStage, certify_expansion, from_consistent_cut_clauses, recover_gauge
from interior_selector_marginal import W, private
from known_parent_xor_gas import BITS, DispersedRing, endpoint_sum
from passive_packet_perfect_sample import weighted_index
from physical_xor_parent_law import ParentStage
from sampler_cut_mixtures import mgg_edges


def partition_support(stage, support):
    remaining = set(support)
    result = []
    while remaining:
        frontier = {remaining.pop()}
        component = set(frontier)
        while frontier:
            frontier = remaining.intersection(set().union(*(stage.port(v) for v in frontier)))
            component.update(frontier)
            remaining.difference_update(frontier)
        result.append(frozenset(component))
    return result


def cut_checks():
    rng = Random(6217)
    cuts = weights = 0
    for side in (2, 3, 4):
        n = side**2
        edges = mgg_edges(side)
        neighbors = [Counter() for _ in range(n)]
        gauge = [rng.randrange(2) for _ in range(n)]
        signed = [(u, v, gauge[u]^gauge[v]) for u, v in edges]
        baseline = recover_gauge(n, signed)
        for u, v in edges:
            neighbors[u][v] += 1
            neighbors[v][u] += 1
        certify_expansion(neighbors)
        for mask in range(1 << n):
            size = mask.bit_count()
            crossed = sum(((mask >> u) ^ (mask >> v)) & 1 for u, v in edges)
            assert 5*crossed >= 2*min(size, n-size)
            cuts += 1
            if n <= 9:
                h = tuple(x ^ (mask >> i & 1) for i, x in enumerate(baseline))
                wrong = sum(h[u]^h[v]^parity for u, v, parity in signed)
                assert wrong == crossed
                for lam in (F(1, 4), F(1, 1 << 96)):
                    odds = 2*lam/(1+lam**2)
                    assert odds**wrong == prod(odds if h[u]^h[v]!=z else 1 for u,v,z in signed)
                    if lam == F(1, 1 << 96):
                        assert odds**wrong <= F(1, 1 << (38*min(size, n-size)))
                    weights += 1
    # A long path violates the spectral promise. An inconsistent parallel output fails gauge decoding.
    bad = [Counter(j for j in (v-1, v+1) if j in range(6)) for v in range(6)]
    for fn, args in ((certify_expansion,(bad,)), (recover_gauge,(2,[(0,1,0),(0,1,1)])),
                     (recover_gauge,(3,[(0,1,1),(1,2,0),(0,2,0)]))):
        try:
            fn(*args)
        except ValueError:
            pass
        else:
            raise AssertionError("a failed promise was accepted")
    return cuts, weights


def literal_coefficients():
    ring, reads = example()
    coefficients = factors = 0
    for out in BITS:
        stage = ObservedCutStage(ParentStage(ring,reads,2), {0:out})
        scalar = stage.scale*(3*W)**len(ring.letters)
        for b in BITS:
            for flipped, opened in (((),()), ((),(2,)), ((5,),(3,)), ((2,),(ring.demand_after,)),
                                    ((0,6),(1,9)), ((2,7),()), ((0,2,5,6),())):
                physical = frozenset(flipped) | {ring.n+j for j in opened}
                tau, _ = ring.objects(b, physical)
                canonical_b = int(2*sum(tau)>ring.n)
                for h in product(BITS, repeat=2):
                    fixed = copy(stage)
                    fixed.pins = dict(enumerate(h))
                    fixed.free = frozenset()
                    actual = native_coefficient(fixed, tau, set(opened))
                    value = F(0)
                    for phase, anchor in enumerate(stage.anchors):
                        if int(phase != 0) != canonical_b:
                            continue
                        support = frozenset(v for v, x in enumerate(tau) if x != canonical_b)
                        support |= {ring.n+j for j in opened}
                        support |= {stage.first_parent+i for i, x in enumerate(h) if x != anchor[i]}
                        if stage.canonical_parents(phase, support) != h:
                            continue
                        parts = partition_support(stage, support)
                        activity = prod(stage.activity(phase,c) for c in parts)
                        assert activity == stage.activity(phase,support)
                        factors += len(parts) > 1
                        value += stage.prefactors[phase]*activity
                    assert scalar*value == actual
                    coefficients += 1
    return coefficients, factors


def printed_tests():
    rng = Random(7162)
    neighborhoods = checked_rows = comparisons = disconnected = 0
    for side in (2, 3):
        n = side**2
        edges = mgg_edges(side)
        signs = [rng.randrange(2) for _ in edges]
        tables = [tuple(x^s for x in (0,1,1,0)) for s in signs]
        rows, outputs, ids = body_fixture(n, edges, tables, 1, 1, 930+side)
        h = {v:rng.randrange(2) for v in ids}
        observed = {o:table[2*h[u]+h[v]] for o,((u,v),table) in outputs.items()}
        body = from_consistent_cut_clauses(rows,3,len(rows)//2,observed,demand_step=1)
        stage, ring = body.stage, body.stage.base
        assert tuple(h[v] for v in body.parent_ids) in stage.anchors[1:]
        assert stage.prefactors[1] == stage.prefactors[2]
        assert F(stage.prefactors[0],stage.prefactors[1]) == ((1+ring.penalty)/2)**ring.n*ring.penalty**sum(observed.values())
        for v in range(stage.first_parent+stage.count):
            ns = stage.port(v) | {v}
            s = sum(u < ring.n for u in ns)
            t = sum(ring.n <= u < stage.first_parent for u in ns)
            p = len(ns)-s-t
            if v < stage.first_parent:
                assert s<=13 and t<=max(84,32+44+2) and p<=4
            else:
                d = sum(stage.neighbors[v-stage.first_parent].values())
                assert s<=5*d+1 and t<=42*d+2 and p<=d+1
            assert all(v in stage.port(u) for u in ns-{v})
            neighborhoods += 1
        words = tuple(rng.choice(g.words) for g in ring.groups)
        parent_ids = tuple(h[v] for v in body.parent_ids)
        tau = tuple(rng.randrange(2) for _ in range(ring.n))
        bits, _ = body.named_draw(parent_ids,(tau,words,()))
        controls = [stage.parent_group(g,parent_ids).controls(tau,w) for g,w in enumerate(words)]
        assert all(bits[v] == x for v,x in observed.items())
        for row,(g,k) in zip(rows,ring.letters):
            assert holds(row,bits)==controls[g][k]
            checked_rows += 1
        for _ in range(50):
            support = frozenset(rng.sample(range(ring.n),rng.randrange(3)))
            support |= {ring.n+j for j in rng.sample(range(len(rows)),rng.randrange(3))}
            support |= {stage.first_parent+i for i in rng.sample(range(n),rng.randrange(3))}
            parts = partition_support(stage,support)
            for chart in range(3):
                assert stage.activity(chart,support)==prod(stage.activity(chart,c) for c in parts)
                comparisons += 1
                disconnected += len(parts)>1
        if side == 2:
            changed = observed.copy()
            first = next(iter(changed))
            changed[first] ^= 1
            for pins in (changed, {k:x for k,x in observed.items() if k!=first}):
                try:
                    from_consistent_cut_clauses(rows,3,0,pins)
                except ValueError:
                    pass
                else:
                    raise AssertionError("contradictory or incomplete printed observation")
    return neighborhoods,checked_rows,comparisons,disconnected


@contextmanager
def scaled_true_tables(scale):
    # A separate contraction control multiplies every true nonprobe letter by an integer.
    # Conditional color laws stay identical, so an independent original trace scores each draw.
    def factor(c,probe):
        return scale if c and not probe else 1

    def scaled_entry(c,probe,left,right):
        return factor(c,probe)*endpoint_sum(c,probe,left,right)

    def scaled_private(c,probe=False):
        return [[z*factor(c,probe) for z in row] for row in private(c,probe)]

    with ExitStack() as stack:
        for module in ("known_parent_xor_gas","physical_xor_parent_law"):
            stack.enter_context(patch(module+".endpoint_sum",scaled_entry))
            stack.enter_context(patch(module+".private",scaled_private))
        yield


def finite_counts_and_draws():
    original = contiguous_fixture(1)
    ring = original.base
    copy_group = next(i for i,g in enumerate(ring.groups) if g.kind == "copy")
    rng = Random(16233)
    checks = 0
    generated = Counter()
    for scale in (1, 1 << 100):
        with scaled_true_tables(scale):
            local = DispersedRing(ring.n, ring.groups, ring.letters, ring.demand_after, ring.spacer,
                                  ring.penalty/scale, ring.demand_step)
            source = ParentStage(local,original.reads,original.count)
            unrestricted = source.exact_count()
            counts = []
            for out in BITS:
                stage = ObservedCutStage(source,{copy_group:out})
                by_parent = {h:stage.fixed_parents(h).exact_count() for h in product(BITS,repeat=2)}
                total = sum(by_parent.values())
                counts.append(total)
                assert stage.count_interval(F(1,8))==(total,total)
                score = F(total,unrestricted)
                assert stage.observation_probability(F(1,4))==(score,score)
                for h,mass in by_parent.items():
                    score = F(mass,total)
                    assert stage.parent_probability(h,F(1,4))==(score,score)
                    checks += 1
                if scale == 1:
                    parent_words, weights = zip(*by_parent.items())
                    def draw(rng):
                        return parent_words[weighted_index(weights, rng)]
                else:
                    draw = stage.prepare_sampler()
                for _ in range(8):
                    h = draw(rng)
                    fixed = stage.fixed_parents(h)
                    completion = fixed.prepare_sampler()(rng)
                    tau, work, _ = completion
                    assert work[copy_group][0] == out
                    trace,p = trace_and_color_probability(fixed,completion)
                    rows = [g.controls(tau,w) for g,w in zip(fixed.groups,work)]
                    enhanced = sum(fixed.groups[g].kind!="probe" and rows[g][slot] for g,slot in fixed.letters)
                    expected = F(trace*scale**enhanced,total)*p
                    assert stage.atom_probability(h,completion,F(1,4))==(expected,expected)
                    generated[scale] += 1
            assert sum(counts)==unrestricted
    return checks, generated[1], generated[1 << 100]


if __name__ == "__main__":
    print("%d exhaustive parent cuts and %d rational signed-gauge weights." % cut_checks(), flush=True)
    print("%d literal marked traces and %d disconnected coefficient products." % literal_coefficients(), flush=True)
    print("%d printed neighborhoods, %d original clauses and %d mixed supports (%d disconnected)." % printed_tests(),flush=True)
    print("%d normalized parent masses, %d original complete atoms and %d strengthened-table three-chart draws." % finite_counts_and_draws())
