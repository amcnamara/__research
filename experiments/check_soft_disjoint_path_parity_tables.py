"""Compare the positive single-round physical sampler and scorer to literal weights."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import prod
from random import Random

from affine_physical_xor_path import local_interval
from check_affine_physical_xor_path import literal_syndrome_masses, literal_weight, scattered
from check_physical_gate_graph import body_fixture
from check_xor_output_parity_path import small
from known_parent_xor_gas import BITS
from passive_packet_perfect_sample import weighted_index
from soft_disjoint_path_parity_tables import SoftDisjointParityStage, from_soft_block_clauses
from xor_output_parity_path import ParityPath, ParityStage


def literal_controls():
    body, rows, chunks = scattered()
    syndrome_masses = literal_syndrome_masses(body, rows, chunks)
    edges = ((0, 1), (1, 2), (2, 3))
    requests = [
        ([((edges[0], edges[1]), [(0, 0), (1, 1)])], F(1, 3)),
        ([(edges, [(0, 1, 0), (1, 0, 1)])], F(1, 7)),
        ([((edges[0],), [(0,)]), ((edges[1], edges[2]), [(0, 0)])], F(3, 5)),
        ([(edges, [])], F(3, 7)), ([(edges, [(1, 1, 1)])], F(1)),
    ]
    rng = Random(94826)
    totals = Counter()
    for conditions, eta in requests:
        def factor(z):
            failed = sum(tuple(z >> edges.index(e) & 1 for e in block) not in choices
                         for block, choices in conditions)
            return eta**failed
        stage = SoftDisjointParityStage(body.stage, conditions, eta, copies=2)
        expected = sum(mass*factor(z) for z, mass in enumerate(syndrome_masses))
        lo, hi = local_interval(stage, F(1, 8))
        assert lo <= expected <= hi <= F(9, 8)*lo
        sample = ParityPath(body, stage).prepare_sampler()
        for _ in range(4):
            named, colors = sample(rng)
            work = tuple(tuple(named[v] for v in ids) for ids in body.work_ids)
            selectors = tuple(named[v] for v in body.selector_ids)
            parents = tuple(named[v] for v in body.parent_ids)
            z = 0
            for g, group in enumerate(stage.base.groups):
                if group.kind == 'copy':
                    z ^= named[body.work_ids[g][0]] << edges.index(tuple(sorted(stage.reads[g])))
            weighted = literal_weight(rows, stage.base, named, colors)*factor(z)
            assert parents[0] == 1 and parents[2] == 0
            assert stage.atom_weight(parents, (selectors, work, colors)) == weighted
            assert stage.observation_factor(work) == factor(z) and stage.allowed(work)
            totals['full draws and atom scores'] += 1
            totals['draws outside preferred tables'] += factor(z) < 1
        totals['partition comparisons'] += 1
    assert totals['draws outside preferred tables'] >= 4
    return totals


def exact_fallback():
    body, _ = small(2, {0: 1, 1: 0})
    edge = (0, 1)
    hard = [ParityStage(body.stage, {edge: z}, copies=2).exact_count() for z in BITS]
    eta = F(3, 7)
    stage = SoftDisjointParityStage(body.stage, [((edge,), [(0,)])], eta, copies=2)
    # Tiny tolerance selects the literal Boolean sum and ternary matrix contraction.
    expected = hard[0]+eta*hard[1]
    assert stage.count_interval(F(1, 16)) == (expected, expected)
    for invalid in (0, F(-1, 2), F(5, 4)):
        try:
            SoftDisjointParityStage(body.stage, [], invalid, copies=2)
        except ValueError:
            continue
        raise AssertionError("invalid positive weight was accepted")


def rational_choice():
    class FixedRank:
        def __init__(self, rank):
            self.rank = rank

        def randrange(self, bound):
            assert bound == 22
            return self.rank

    weights = [F(1, 3), 0, F(1, 14), F(5, 42)]
    counts = Counter(weighted_index(weights, FixedRank(i)) for i in range(22))
    assert counts == {0: 14, 2: 3, 3: 5}


def printed_entry():
    edges = [(i, i+1) for i in range(4) for _ in range(24)]
    clauses, _, parents = body_fixture(5, edges, None, 1, 1, 8783)
    path = [(parents[i], parents[i+1]) for i in range(4)]
    requests = [(path[::2], [(1, 0), (0, 1)]), (path[1::2], [(0, 0), (1, 1)])]
    eta = F(2, 7)
    native = from_soft_block_clauses(clauses, 2, 19, requests, eta)
    stage = native.stage
    assert sorted(len(groups) for block in stage.blocks for groups in block) == [24]*4
    for b in BITS:
        lam = stage.base.penalty
        p = 2*lam/(1+lam)**2 if b else lam/(1+lam)
        odd = (1-(1-2*p)**24)/2
        parity = (1-odd, odd)
        local = [sum(prod(parity[bit] for bit in word)*(1 if word in preferred else eta)
                     for word in product(BITS, repeat=2)) for _, preferred in requests]
        assert stage.reference(b) == stage.source.reference(b)*prod(local)
    return len(clauses)


if __name__ == "__main__":
    rational_choice()
    print(dict(literal_controls()), flush=True)
    exact_fallback()
    print("Exact positive partition agrees with two independently clamped counts.", flush=True)
    print(f"Two chart masses checked through the printed {printed_entry()}-clause entry point.")
