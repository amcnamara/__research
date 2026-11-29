"""Independent translated-dual, flag, count and microscopic checks for layered bases."""

from collections import defaultdict
from dataclasses import replace
from fractions import Fraction as F
from itertools import product
from math import prod
from random import Random
from unittest.mock import patch

import affine_physical_xor_path as physical
import binary_column_base_packing as packing
import layered_column_bases_on_the_physical_xor_path as layered
from check_affine_physical_xor_path import literal_syndrome_masses, literal_weight, scattered
from check_packed_bases_on_the_physical_xor_path import exact_random_program, from_columns
from check_physical_gate_graph import body_fixture, holds
from interior_selector_marginal import IDENTITY, bridge, mul, private
from physical_xor_parent_law import ParentStage
from xor_output_parity_path import ParityPath, ParityStage


def basis_mixture(columns, bases, dual, eta):
    if not bases:
        return F(1)
    exponent = len(bases)
    return sum(eta**(exponent*sum(physical.parity(dual & columns[i]) for i in base))
               for base in bases)/len(bases)


def word_probability(means, word, sites):
    return prod((1 + (-1)**(word >> i & 1)*means[i])/2 for i in sites)


def translated_programs():
    proposals = atoms = intervals = translated = 0
    matrices = [
        ((1, 3, 2), 2, {0}), ((3, 2, 2, 1), 2, {0}),
        ((1, 2, 3), 2, set()), ((1, 2, 3), 2, {0, 1, 2}),
        ((0, 2, 3, 1), 2, {0, 1}), ((2, 1, 4, 3, 7), 3, {0, 1, 3}),
    ]
    def coin(probability, rng):
        return rng.coin(probability)
    with patch.object(physical, 'coin', coin), patch.object(packing, 'coin', coin):
        for columns, rank, internal in matrices:
            width = len(columns)
            for eta in (F(0), F(3, 5)):
                original = dict(enumerate(columns))
                env = layered.LayeredBasisEnvelope(original, rank, internal, eta)
                exact = exact_random_program(lambda rng: env.propose(rng))
                for dual in range(1 << rank):
                    weight = prod(basis_mixture(original, part.bases, dual, eta)
                                  for part in env.packings)
                    assert weight == env.weight(dual)
                    assert exact.get((dual, weight), 0) == weight/env.normalizer
                    assert weight >= eta**sum(physical.parity(dual & c) for c in columns)
                    proposals += 1
                if original == {0: 1, 1: 3, 2: 2} and internal == {0} and eta:
                    # Flipping the earlier bit changes both suffix masses to the same value.
                    assert env.weight(0) > env.weight(2)
                    assert env.weight(1) == env.weight(3)
                    translated += 1
            eta = F(2, 3)
            for rhs in range(1 << rank):
                system = from_columns(columns, rank, rhs)
                env = layered.LayeredBasisEnvelope(system.columns, system.rank, internal, eta)
                for exterior in (0, 1):
                    means = {i: (-1)**(i+exterior)*eta/(1+(i+exterior) % 3)
                             for i in system.support}
                    def attempt(rng):
                        dual, weight = env.propose(rng)
                        return physical.complete_flagged_syndromes(system, means, dual, weight, rng)
                    law = exact_random_program(attempt)
                    for word in range(1 << width):
                        mass = 0
                        if not (word & ~system.mask) and system.accepts(word):
                            mass = word_probability(means, word, system.support)
                        assert law.get(word, 0) == (1 << rank)*mass/env.normalizer
                        atoms += 1
                    assert (1-law.get(None, 0))*env.normalizer >= env.lower
                # Strictly positive pin intervals on a correlated mixture of signed exteriors.
                def pin(mask, word, err):
                    assert not word & ~mask
                    mass = sum(weight*word_probability(
                        {i: (-1)**(i+sign)*eta/(1+(i+sign) % 3) for i in system.support},
                        word, physical.sites(mask)) for sign, weight in enumerate((F(3, 7), F(4, 7))))
                    return mass/(1+err/4), mass*(1+err/4)
                eps = F(1, 8)
                expected = sum(pin(system.mask, word, F(0))[0] for word in system.solutions())
                lo, hi = layered.layered_fourier_interval(system, env, eps, pin)
                assert lo <= expected <= hi <= (1+eps)*lo
                intervals += 1
    assert translated
    return proposals, atoms, intervals


def three_layer_enumeration():
    # The two-layer implementation is independent of this genuinely nested example.
    columns = (1, 1, 2, 3, 4, 5, 6)
    layers = ((0, 1), (2, 3), (4, 5, 6))
    eta = F(2, 5)
    def factor(indices, dual):
        return basis_mixture(columns, [(i,) for i in indices], dual, eta)
    rates = [eta**len(indices) for indices in layers]
    lower = prod(1-x for x in rates)
    normalizer = prod(1+x for x in rates)
    partial = {0: F(1)}
    branches = 0
    for j, indices in enumerate(layers):
        extended = {}
        for prefix, probability in partial.items():
            weights = [factor(indices, prefix | (b << j)) for b in (0, 1)]
            assert sum(weights) == 1+rates[j]
            for b, weight in enumerate(weights):
                extended[prefix | (b << j)] = probability*weight/(1+rates[j])
                branches += 1
        partial = extended
    for dual, probability in partial.items():
        majorant = prod(factor(indices, dual) for indices in layers)
        assert probability == majorant/normalizer
        assert eta**sum(physical.parity(dual & x) for x in columns) <= majorant
    # All translated syndromes and all choices of the seven single-column bias signs.
    by_syndrome = defaultdict(F)
    for word in range(1 << len(columns)):
        syndrome = 0
        for i, column in enumerate(columns):
            if word >> i & 1:
                syndrome ^= column
        by_syndrome[syndrome] += word_probability([eta]*len(columns), word, range(len(columns)))
    checks = 0
    for signs in range(1 << len(columns)):
        offset = 0
        for i, column in enumerate(columns):
            if signs >> i & 1:
                offset ^= column
        for rhs in range(8):
            assert lower <= 8*by_syndrome[rhs ^ offset] <= normalizer
            checks += 1
    return branches, checks


def boundary_cases():
    eta = F(3, 5)
    # Two repeated unit columns in the first direction and three in the second
    # attain both bounds, with RHS 11 and 00 respectively.
    columns = (1, 1, 2, 2, 2)
    for rhs in (0, 3):
        system = from_columns(columns, 2, rhs)
        env = layered.LayeredBasisEnvelope(system.columns, 2, {0, 1}, eta)
        mass = sum(word_probability([eta]*5, w, range(5)) for w in system.solutions())
        assert 4*mass == (env.normalizer if rhs == 0 else env.lower)
    # A pinned coordinate disappears from the matrix but its value shifts the RHS.
    for value in (0, 1):
        for rhs in range(4):
            system = from_columns((1, 3, 2), 2, rhs, pins={0: value})
            env = layered.LayeredBasisEnvelope(system.columns, 2, {0, 1}, eta)
            assert env.ranks == (1, 1)
            def pin(mask, word, _err):
                mass = word_probability([0, eta, -eta], word, physical.sites(mask))
                return mass, mass
            words = [w for w in range(8) if w & 1 == value and
                     ((physical.parity(w & 3) | (physical.parity(w & 6) << 1)) == rhs)]
            target = sum(pin(6, w, 0)[0] for w in words)
            lo, hi = layered.layered_fourier_interval(system, env, F(1, 10), pin)
            assert lo <= target <= hi <= F(11, 10)*lo
    empty = layered.LayeredBasisEnvelope({}, 0, {0}, eta)
    def base(_mask, _word, _err):
        return F(17, 18), F(1)
    for consistent in (False, True):
        system = physical.AffineSystem(1, [(1, int(consistent))], {0: 1})
        expected = base(0, 0, 0) if consistent else (0, 0)
        assert layered.layered_fourier_interval(system, empty, F(1, 10), base) == expected
    return 12


def suffix_counts():
    eta = F(1, 2)
    eps = F(1, 8)
    # Eighteen packed bases inside and just one outside. The mixed column makes the
    # preferred suffix depend on an earlier dual bit for some right hand sides.
    columns = (1, 2, 4)*18 + (9, 18)
    probes = truncations = 0
    for rhs in (0, 11, 31):
        system = from_columns(columns, 5, rhs)
        internal = set(range(54))
        env = layered.LayeredBasisEnvelope(system.columns, system.rank, internal, eta)
        heights, tail, count, lower = layered.layered_fourier_budget(env, eps)
        kept = set(env.retained_words(heights))
        assert 0 in kept and len(kept) <= count
        assert sum(env.weight(u) for u in range(32) if u not in kept) <= tail
        assert lower == env.lower and len(kept) < 32
        truncations += 32-len(kept)
        answers = []
        def pin(mask, word, err):
            answers.append(mask)
            means = {i: (-1)**(i % 3)*eta for i in physical.sites(mask)}
            mass = word_probability(means, word, physical.sites(mask))
            return mass/(1+err/8), mass*(1+err/8)
        # Direct forward recurrence across all columns; the DP never uses Fourier signs.
        law = {0: F(1)}
        for i, column in enumerate(columns):
            p = (1-(-1)**(i % 3)*eta)/2
            new = defaultdict(F)
            for syndrome, mass in law.items():
                new[syndrome] += (1-p)*mass
                new[syndrome ^ column] += p*mass
            law = new
        lo, hi = layered.layered_fourier_interval(system, env, eps, pin)
        assert lo <= law[rhs] <= hi <= (1+eps)*lo
        probes += len(answers)
    return truncations, probes


def literal_completions():
    body, rows, blocks = scattered(edge_count=3)
    sums = literal_syndrome_masses(body, rows, blocks)
    local = ParityPath(body, ParityStage(body.stage, {}, 2))
    names = {abs(v) for row in rows for v in row}
    rng = Random(92291)
    draws = 0
    for rhs in range(4):
        target = physical.AffineParityPath(local, [(3, rhs & 1), (6, rhs >> 1)])
        internal = {0}
        actual = sum(sums[w] for w in target.system.solutions())
        eps = F(1, 5)
        lo, hi = layered.layered_count_interval(target, internal, eps)
        assert lo <= actual <= hi <= (1+eps)*lo
        obs_lo, obs_hi = target.observation_probability(eps, 'layered', internal=internal)
        assert obs_lo <= F(actual, sum(sums)) <= obs_hi <= (1+eps)*obs_lo
        draw = layered.prepare_layered_sampler(target, internal)
        for _ in range(2):
            bits, colors = draw(rng)
            assert set(bits) == names and target.system.accepts(target._word(bits))
            assert all(bits[body.parent_ids[j]] == b for j, b in body.stage.pins.items())
            parents = tuple(bits[v] for v in body.parent_ids)
            completion = (tuple(bits[v] for v in body.selector_ids),
                          tuple(tuple(bits[v] for v in names) for names in body.work_ids), colors)
            score = literal_weight(rows, body.stage.base, bits, colors)
            assert score == local.stage.atom_weight(parents, completion)
            assert F(score, hi) <= F(score, actual) <= F(score, lo) <= (1+eps)*F(score, hi)
            atom_lo, atom_hi = target.atom_probability(parents, completion, eps, 'layered',
                                                       internal=internal)
            assert atom_lo <= F(score, actual) <= atom_hi <= (1+eps)*atom_lo
            tampered = list(completion[1])
            g = local.stage.edge_groups[0][0]
            tampered[g] = (1-tampered[g][0], *tampered[g][1:])
            assert target.atom_probability(parents, (completion[0], tampered, colors),
                                           eps, 'layered', internal=internal) == (0, 0)
            draws += 1
    return len(rows), len(sums), draws


def full_geometry():
    edges = [(j, j+1) for j in range(3) for _ in range(24)]
    rows, metadata, parents = body_fixture(4, edges, None, 1, 1, 86711)
    path = list(zip(parents, parents[1:]))
    equations = [(path[:2], 1), (path[1:], 0)]
    target = physical.from_affine_clauses(rows, 2, 17, {}, equations, {parents[0]: 1}, 0)
    env = layered.LayeredBasisEnvelope(target.system.columns, target.system.rank, {0}, target.eta)
    rng = Random(59253)
    occurrences = defaultdict(list)
    for j, row in enumerate(rows):
        for literal in row:
            if abs(literal) in metadata:
                occurrences[abs(literal)].append(j)
    checks = draws = 0
    signs = set()
    for _ in range(4):
        bits = {abs(v): rng.randrange(2) for row in rows for v in row}
        bits[parents[0]] = 1
        colors = tuple(rng.randrange(3) for _ in range(3*len(rows)))
        entries = target.output_entries(target.system.support, bits, colors)
        for seq in entries.values():
            for v, odds in seq:
                saved = bits[v]
                weights = []
                for bits[v] in (0, 1):
                    weights.append(prod(private(holds(rows[j], bits))[colors[3*j]][colors[3*j+1]]
                                        for j in occurrences[v]))
                bits[v] = saved
                assert odds == F(weights[1], sum(weights))
                signs.add((2*odds > 1)-(2*odds < 1))
                checks += 1
        means = {i: prod(1-2*p for _, p in seq) for i, seq in entries.items()}
        for _ in range(4):
            dual, weight = env.propose(rng)
            word = physical.complete_flagged_syndromes(target.system, means, dual, weight, rng)
            if word is None:
                continue
            for i, seq in entries.items():
                physical.write_parity(bits, seq, word >> i & 1, rng)
            assert target._word(bits) == word and target.system.accepts(word)
            body = target.local.body
            parents_out = tuple(bits[v] for v in body.parent_ids)
            completion = (tuple(bits[v] for v in body.selector_ids),
                          tuple(tuple(bits[v] for v in names) for names in body.work_ids), colors)
            assert target.local.stage.atom_weight(parents_out, completion) == literal_weight(
                rows, body.stage.base, bits, colors)
            draws += 1
    assert {-1, 1} <= signs and draws
    return len(rows), checks, draws


def grouped_evidence_mass(body, blocks, columns, rhs):
    """Contract the actual ordered clauses by edge, retaining the full syndrome and ring color."""
    ring = body.stage.base
    letters = {(truth, probe, shift): mul(private(truth, probe),
                                          [[n//3 for n in row] for row in bridge(ring.spacer, shift)])
               for truth, probe, shift in product((0, 1), repeat=3)}
    positioned = []
    cursor = 0
    for hidden, chunk in blocks:
        positioned.append((hidden, [(j, row) for j, (_, _, row) in enumerate(chunk, cursor)]))
        cursor += len(chunk)
    assert cursor == len(ring.letters)
    def add(a, b):
        return [[x+y for x, y in zip(left, right)] for left, right in zip(a, b)]
    bits = {body.parent_ids[j]: value for j, value in body.stage.pins.items()}
    def block_matrix(block):
        hidden, rows = block
        outcomes = []
        for value in ((0,) if hidden is None else (0, 1)):
            if hidden is not None:
                bits[hidden] = value
            mat = IDENTITY
            for index, row in rows:
                mat = mul(mat, letters[holds(row, bits), len(row) == 1, index == ring.demand_after])
            outcomes.append(mat)
        return outcomes[0] if hidden is None else add(*outcomes)
    total = 0
    for bits[body.selector_ids[0]] in (0, 1):
        partial = {0: IDENTITY}
        for i, col in enumerate(columns):
            pair = []
            for g in (2*i, 2*i+1):
                outputs = []
                for bits[body.work_ids[g][0]] in (0, 1):
                    mat = IDENTITY
                    for blk in positioned[5*g:5*g+5]:
                        mat = mul(mat, block_matrix(blk))
                    outputs.append(mat)
                pair.append(outputs)
            even = add(mul(pair[0][0], pair[1][0]), mul(pair[0][1], pair[1][1]))
            odd = add(mul(pair[0][0], pair[1][1]), mul(pair[0][1], pair[1][0]))
            new = {}
            for syndrome in partial.keys() | {u ^ col for u in partial}:
                terms = [mul(partial[key], mat) for key, mat in ((syndrome, even), (syndrome ^ col, odd))
                         if key in partial]
                new[syndrome] = add(*terms) if len(terms) == 2 else terms[0]
            partial = new
        mat = partial[rhs]
        for blk in positioned[10*len(columns):]:
            mat = mul(mat, block_matrix(blk))
        total += sum(mat[i][i] for i in range(3))
    return total


def automatic_physical_split():
    columns = tuple(range(1, 16)) + (17,)
    rhs = 21
    system = from_columns(columns, 5, rhs)
    body, rows, blocks = scattered(edge_count=len(columns), grouped=True)
    fixed = {j: int(j % 3 == 0) for j in range(len(body.parent_ids))}
    body = replace(body, stage=ParentStage(body.stage.base, body.stage.reads, len(fixed), fixed))
    target = physical.AffineParityPath(ParityPath(body, ParityStage(body.stage, {}, 2)), system.basis)
    env = target.layered_envelope
    assert target.eta == F(1, 9) and env.ranks == (4, 1)
    assert env.internal == frozenset(range(15))
    actual = grouped_evidence_mass(body, blocks, columns, rhs)
    eps = F(1, 10)
    with patch.object(layered, 'layered_count_interval', wraps=layered.layered_count_interval) as counter:
        lo, hi = target.count_interval(eps)
    counter.assert_called_once()
    assert lo <= actual <= hi <= (1+eps)*lo
    with patch.object(env, 'propose', wraps=env.propose) as proposal:
        bits, colors = target.prepare_sampler()(Random(31015))
    assert proposal.called and target.system.accepts(target._word(bits))
    assert set(bits) == {abs(v) for row in rows for v in row}
    parents = tuple(bits[v] for v in body.parent_ids)
    assert parents == tuple(fixed[j] for j in range(len(fixed)))
    completion = (tuple(bits[v] for v in body.selector_ids),
                  tuple(tuple(bits[v] for v in names) for names in body.work_ids), colors)
    assert target.local.stage.atom_weight(parents, completion) == literal_weight(
        rows, body.stage.base, bits, colors)
    return len(rows), env.ranks, len(bits), len(colors)


if __name__ == '__main__':
    print('Exact two-layer proposals, signed atoms and mixture intervals', translated_programs(), flush=True)
    print('Three-layer conditional transitions and sign/syndrome bounds', three_layer_enumeration(), flush=True)
    print('Sharp bounds, pinned columns and rank-zero cases', boundary_cases(), flush=True)
    print('Robust-prefix omissions and signed pin queries', suffix_counts(), flush=True)
    print('Full 24-copy rows, local odds and given-exterior completions', full_geometry(), flush=True)
    print('Scattered native rows, exact syndrome masses and full draws', literal_completions(), flush=True)
    print('Automatic physical split, counted and sampled', automatic_physical_split(), flush=True)
