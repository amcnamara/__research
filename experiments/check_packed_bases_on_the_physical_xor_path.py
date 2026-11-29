"""Exact packing certificates, full rational flag laws, and literal physical outputs."""

from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product
from math import prod
from random import Random
from unittest.mock import patch

import affine_physical_xor_path as physical
import binary_column_base_packing as packing
from check_affine_physical_xor_path import literal_syndrome_masses, literal_weight, scattered
from check_physical_gate_graph import body_fixture, holds
from interior_selector_marginal import private
from xor_output_parity_path import ParityPath, ParityStage


def span_rank(columns):
    span = {0}
    for value in columns:
        span |= {word ^ value for word in span}
    return len(span).bit_length()-1


def check_packing(rng):
    count = 0
    for rank, width in ((1, 4), (2, 5), (3, 7), (4, 9)):
        matrices = (combinations_with_replacement(range(1, 1 << rank), width) if rank < 3
                    else (rng.choices(range(1, 1 << rank), k=width) for _ in range(300)))
        for values in matrices:
            if span_rank(values) < rank:
                continue
            names = rng.sample(range(2*width), width)
            columns = dict(zip(names, values))
            result = packing.maximum_packing(columns, rank)
            expected = min((width-size)//(rank-h)
                           for size in range(width+1) for subset in combinations(names, size)
                           if (h := span_rank(columns[i] for i in subset)) < rank)
            assert len(result.bases) == expected
            assert len(set().union(*result.bases)) == expected*rank
            for block in result.bases:
                units = packing.dual_units([columns[i] for i in block])
                assert all(physical.parity(dual & columns[i]) == (j == k)
                           for k, dual in enumerate(units) for j, i in enumerate(block))
            u = result.obstruction
            assert width-len(u) < (expected+1)*(rank-span_rank(columns[i] for i in u))
            count += 1
    # Greedy takes 1,2 in its first basis and is then stuck on two equal columns.
    assert len(packing.maximum_packing(dict(enumerate((1, 2, 3, 3))), 2).bases) == 2
    return count


def from_columns(columns, rank, rhs, pins=None):
    rows = [(sum(((value >> j) & 1) << i for i, value in enumerate(columns)), (rhs >> j) & 1)
            for j in range(rank)]
    return physical.AffineSystem(len(columns), rows, pins or {})


def envelope(system, eta):
    result = packing.maximum_packing(system.columns, system.rank)
    return packing.BasisEnvelope(system.columns, system.rank, result.bases, eta)


class Branch(Exception):
    def __init__(self, outcomes):
        self.outcomes = outcomes


class ExactCoins:
    def __init__(self, prefix):
        self.prefix = iter(prefix)

    def choice(self, outcomes):
        try:
            return next(self.prefix)
        except StopIteration:
            raise Branch(outcomes) from None

    def randrange(self, stop):
        return self.choice([(i, F(1, stop)) for i in range(stop)])

    def getrandbits(self, width):
        return self.randrange(1 << width)

    def coin(self, probability):
        assert 0 <= probability <= 1
        if probability in (0, 1):
            return bool(probability)
        return self.choice(((True, probability), (False, 1-probability)))


def exact_random_program(draw):
    law = defaultdict(F)
    stack = [((), F(1))]
    while stack:
        prefix, mass = stack.pop()
        try:
            value = draw(ExactCoins(prefix))
        except Branch as split:
            stack.extend((prefix+(outcome,), mass*p) for outcome, p in split.outcomes)
        else:
            law[value] += mass
    assert sum(law.values()) == 1
    return law


def packed_flag_laws():
    eta = F(3, 5)
    mixtures = ((F(2, 7), (eta, -eta, eta, -eta)), (F(5, 7), (F(0), F(1, 5), F(-1, 2), eta)))
    checked = 0
    with patch.object(physical, 'coin', lambda p, rng: rng.coin(p)), \
         patch.object(packing, 'coin', lambda p, rng: rng.coin(p)):
        for columns in ((1, 2, 3, 3), (1, 2, 1, 2)):
            for rhs in range(4):
                system = from_columns(columns, 2, rhs)
                env = envelope(system, eta)
                assert sum(env.weight(u) for u in range(4)) == env.normalizer
                joint = {}
                for exterior, (mass, means) in enumerate(mixtures):
                    def draw(rng):
                        dual, weight = env.propose(rng)
                        return physical.complete_flagged_syndromes(system, means, dual, weight, rng)
                    law = exact_random_program(draw)
                    for word in range(16):
                        target = prod((1+(-1)**(word >> i & 1)*v)/2 for i, v in enumerate(means))
                        target *= system.accepts(word)
                        assert law.get(word, 0) == 4*target/env.normalizer
                        joint[exterior, word] = mass*target
                        checked += 1
                assert env.lower <= 4*sum(joint.values()) <= env.normalizer
    # All exterior signs and all syndromes on six distinct columns.
    columns = (1, 2, 4, 3, 5, 7)
    for rhs in range(8):
        system = from_columns(columns, 3, rhs)
        env = envelope(system, eta)
        assert env.normalizer == F(39304, 15625)
        for magnitude in (eta, F(2, 5)):
            for signs in range(64):
                mass = sum(prod((1+(-1)**((word ^ signs) >> i & 1)*magnitude)/2 for i in range(6))
                           for word in system.solutions())
                assert env.lower <= 8*mass <= env.normalizer
                checked += 1
    return checked


def interval_controls(rng):
    intervals = calls = clipped = 0
    for width in range(2, 8):
        for _ in range(20):
            rank = rng.randrange(1, min(width, 4)+1)
            cols = list(range(1, 1 << rank))
            cols = rng.choices(cols, k=width-rank)+[1 << j for j in range(rank)]
            stored = {0: rng.randrange(2)} if rng.randrange(2) else {}
            system = from_columns(cols, rank, rng.randrange(1 << rank), stored)
            if not system.consistent or not system.rank:
                continue
            eta = F(1, rng.choice((2, 3, 10)))
            env = envelope(system, eta)
            exteriors = [tuple(rng.choice((-eta, -eta/2, F(0), eta)) for _ in cols) for _ in range(2)]
            def mass(mask, word):
                return sum(p*prod((1+(-1)**(word >> i & 1)*m[i])/2 for i in physical.sites(mask))
                           for p, m in zip((F(1, 5), F(4, 5)), exteriors))
            def pin(mask, word, err):
                nonlocal calls
                calls += 1
                val = mass(mask, word)
                return val/(1+err/4), val*(1+err/4)
            height, _, _, _ = physical.fourier_budget(system, eta, F(1, 9), env)
            kept = set(env.light_words(height))
            for u in range(1, 1 << system.rank):
                weights = [sum(physical.parity(u & x) for x in b) for b in env.blocks]
                assert (u in kept) == (min(weights) <= height)
                assert env.weight(u) >= eta**sum(physical.parity(u & v) for v in system.columns.values())
            clipped += height < system.rank
            target = sum(mass(system.mask, word) for word in system.solutions())
            lo, hi = physical.fourier_interval(system, eta, F(1, 9), pin, env)
            assert lo <= target <= hi <= F(10, 9)*lo
            intervals += 1
    return intervals, calls, clipped


def distinct_cycles(prime, copies):
    edges = [(v, (v+step) % prime) for step in range(1, copies+1) for v in range(prime)]
    cols = [((1 << u) ^ (1 << v)) >> 1 for u, v in edges]
    return from_columns(cols, prime-1, (1 << (prime//2))-1)


def cycle_controls():
    records = []
    for p, copies in ((7, 2), (13, 4), (31, 15), (61, 18), (127, 21)):
        system = distinct_cycles(p, copies)
        assert len(system.columns) == len(set(system.columns.values())) == p*copies
        env = envelope(system, F(1, 2))
        assert len(env.blocks) == copies and all(len(block) == 1 for block in system.banks)
        if p <= 13:
            weights = [sum(physical.parity(u & c) for c in system.columns.values())
                       for u in range(1, 1 << system.rank)]
            assert min(weights) == 2*copies
            continue
        queries = []
        def uniform_pin(mask, word, err):
            queries.append(mask.bit_count())
            return (F(1, 1 << mask.bit_count()),)*2
        lo, hi = physical.fourier_interval(system, F(1, 2), F(1, 20), uniform_pin, env)
        assert lo <= F(1, 1 << (p-1)) <= hi <= F(21, 20)*lo
        assert queries == [0] and env.normalizer < 2*env.lower
        records.append((system.rank, len(system.columns), copies, 2*copies, len(queries)))
    return records


def scattered_physical(rng):
    body, flat, blocks = scattered(edge_count=4)
    sums = literal_syndrome_masses(body, flat, blocks)
    local = ParityPath(body, ParityStage(body.stage, {}, 2))
    scores = draws = 0
    for rhs in range(4):
        target = physical.AffineParityPath(local, [(13, rhs & 1), (14, rhs >> 1)])
        assert len(target.basis_packing.bases) == 2
        exact = sum(sums[word] for word in target.system.solutions())
        for method in ('packing', 'auto'):
            lo, hi = target.observation_probability(F(1, 5), method)
            assert lo <= F(exact, sum(sums)) <= hi <= F(6, 5)*lo
            draw = target.prepare_sampler(method)
            bits, colors = draw(rng)
            assert target.system.accepts(target._word(bits))
            assert set(bits) == {abs(v) for row in flat for v in row}
            parents = tuple(bits[v] for v in body.parent_ids)
            work = tuple(tuple(bits[v] for v in group) for group in body.work_ids)
            completion = tuple(bits[v] for v in body.selector_ids), work, colors
            literal = literal_weight(flat, body.stage.base, bits, colors)
            assert literal == local.stage.atom_weight(parents, completion)
            lo, hi = target.atom_probability(parents, completion, F(1, 5), method)
            assert lo <= F(literal, exact) <= hi <= F(6, 5)*lo
            scores += 2
            draws += 1
    return len(sums), scores, draws


def complete_print(rng):
    edges = [(j, j+1) for j in range(6) for _ in range(24)]
    rows, metadata, parents = body_fixture(7, edges, None, 1, 1, 87622)
    path = [(parents[j], parents[j+1]) for j in range(6)]
    columns = (1, 2, 4, 3, 5, 7)
    equations = [([path[i] for i, c in enumerate(columns) if c >> j & 1], j % 2) for j in range(3)]
    target = physical.from_affine_clauses(rows, 2, 17, {}, equations, {parents[0]: 1}, 0)
    assert len(target.basis_packing.bases) == 2 and len(set(target.system.columns.values())) == 6
    bits = {abs(v): rng.randrange(2) for row in rows for v in row}
    bits[parents[0]] = 1
    colors = tuple(rng.randrange(3) for _ in range(3*len(rows)))
    entries = target.output_entries(target.system.support, bits, colors)
    occurrences = defaultdict(list)
    for j, row in enumerate(rows):
        for v in row:
            if abs(v) in metadata:
                occurrences[abs(v)].append(j)
    for seq in entries.values():
        for v, odds in seq:
            saved = bits[v]
            weights = []
            for bits[v] in (0, 1):
                weights.append(prod(private(holds(rows[j], bits))[colors[3*j]][colors[3*j+1]]
                                    for j in occurrences[v]))
            assert odds == F(weights[1], sum(weights))
            bits[v] = saved
    means = {i: prod(1-2*p for _, p in seq) for i, seq in entries.items()}
    for _ in range(8):
        dual, weight = target.packed_envelope.propose(rng)
        word = physical.complete_flagged_syndromes(target.system, means, dual, weight, rng)
        if word is not None:
            for i, seq in entries.items():
                physical.write_parity(bits, seq, word >> i & 1, rng)
            assert target._word(bits) == word and target.system.accepts(word)
    for word in target.system.solutions():
        for i, seq in entries.items():
            bits[seq[0][0]] ^= (target._word(bits) ^ word) >> i & 1
        body = target.local.body
        complete = (tuple(bits[v] for v in body.selector_ids),
                    tuple(tuple(bits[v] for v in gs) for gs in body.work_ids), colors)
        assert target.local.stage.atom_weight(tuple(bits[v] for v in body.parent_ids), complete) == literal_weight(
            rows, body.stage.base, bits, colors)
    return len(rows), len(occurrences), 1 << target.system.nullity


if __name__ == '__main__':
    rng = Random(612851)
    print('Maximum packing and obstruction certificates:', check_packing(rng), flush=True)
    print('Exact signed exterior, flag and target comparisons:', packed_flag_laws(), flush=True)
    print('Latent-mixture counts (systems, pin intervals, truncated tails):', interval_controls(rng), flush=True)
    print('Distinct graphic columns (rank, columns, bases, true distance, pin calls):', cycle_controls(), flush=True)
    print('Full 24-copy geometry (printed rows, checked odds, absolute atoms):', complete_print(rng), flush=True)
    print('Scaled physical draw (exact syndrome masses, scores, complete draws):', scattered_physical(rng))
