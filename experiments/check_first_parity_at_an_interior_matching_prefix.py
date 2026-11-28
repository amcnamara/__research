"""Literal formula-table tails and physical first-bit bounds at a proper matching prefix."""

from collections import Counter
from decimal import Decimal as D, MAX_EMAX, MIN_EMIN, ROUND_CEILING, ROUND_FLOOR, localcontext
from fractions import Fraction as F
from itertools import product
from math import prod
from random import Random

from affine_physical_xor_path import disjoint_stage_sampler, local_interval
from check_affine_physical_xor_path import literal_syndrome_masses, literal_weight, scattered
from check_affine_xor_path_evidence import direct_loss, encode, evidence_rows
from check_two_layers_of_path_observations import layers_for_rows, lift
from disjoint_xor_parity_blocks import DisjointParityStage
from first_parity_at_an_interior_matching_prefix import (
    formula_tables, padded_prefix, prefix_words, projected_round, round_given_prefix, tail_inventory, variable_components,
)
from literal_guarded_quartet_transfer import positive_power
from reading_one_affine_path_syndrome import corner_clause
from xor_output_parity_path import ParityPath, ParityStage


def decoded_prefix(clauses, assignment):
    return tuple((encode([row], assignment) >> j) & 1 for row in clauses for j in range(7) for _ in range(6))


def printed_cases(rng):
    cases = [((1, 1, 1), (-1, 2, -1), (2, 2, -2)),
             ((1, 2, 3), (4, 5, 6)), ((4, -3, -1), (1, 2, 3), (-4, 2, -2), (3, 3, 1))]
    cases += [tuple(tuple(rng.choice((-2, -1, 1, 2)) for _ in range(3)) for _ in range(j))
              for j in range(1, 6)]
    comparisons = sparse = projected = completions = 0
    signs = Counter()
    for clauses in cases:
        k = 42*len(clauses)
        triples, checks, _ = layers_for_rows(k//6, evidence_rows(clauses))
        tables = list(formula_tables(clauses))
        for (scope, allowed), mask in zip(tables, triples):
            assert allowed == ((0, 0, 0), (1, 1, 1)) and sum(1 << i for i in scope) == mask
            sparse += 1
        for (scope, allowed), (mask, rhs) in zip(tables[len(triples):], checks, strict=True):
            assert sum(1 << i for i in scope) == mask
            assert set(allowed) == {z for z in product((0, 1), repeat=len(scope)) if sum(z) % 2 == rhs}
            sparse += 1
        all_sites = [i for scope, _ in tables for i in scope]
        assert len(set(all_sites)) == len(all_sites)
        for cut in range(len(clauses)+1):
            inventory = tail_inventory(clauses, cut)
            free = {i for i in range(42*cut, k)}-set(all_sites)
            assert len(free) == inventory.unused
            names = sorted({abs(x) for row in clauses[:cut] for x in row})
            options = set(prefix_words(clauses, cut))
            assert len(options) == 1 << len(names)
            for bits in product((0, 1), repeat=len(names)):
                x = dict(zip(names, bits))
                prefix = decoded_prefix(clauses[:cut], x)
                assert prefix in options
                pins = dict(enumerate(prefix))
                words = lift(encode(clauses[:cut], x))
                assert tuple((words >> j) & 1 for j in range(len(prefix))) == prefix
                # Independently restrict each literal dense mask and sum the disjoint free letters.
                factors = []
                for mask in triples:
                    sites = tuple(i for i in range(mask.bit_length()) if mask >> i & 1)
                    factors.append((sites, ((0,)*3, (1,)*3)))
                for mask, rhs in checks:
                    sites = tuple(i for i in range(mask.bit_length()) if mask >> i & 1)
                    factors.append((sites, tuple(z for z in product((0, 1), repeat=len(sites)) if sum(z) % 2 == rhs)))
                polynomials = []
                for scope, allowed in factors:
                    polynomials.append(tuple(sum(z[j] for j, i in enumerate(scope) if i >= len(prefix))
                                             for z in allowed if all(i not in pins or z[j] == pins[i]
                                                                    for j, i in enumerate(scope))))
                for q in (F(2, 7), F(1, 2**89)):
                    literal = (1+q)**len(free)*prod(sum(q**e for e in powers) for powers in polynomials)
                    assert literal == inventory.shared_weight(q)*q**inventory.forced_ones(x)
                    comparisons += 1
                conditions = round_given_prefix(clauses, prefix)
                assert len({i for scope, _ in conditions for i in scope}) == sum(len(scope) for scope, _ in conditions)
                draw = dict(pins)
                for scope, allowed in conditions:
                    draw.update(zip(scope, rng.choice(allowed)))
                for i in free:
                    draw[i] = rng.randrange(2)
                assert all(tuple(draw[i] for i in scope) in allowed for scope, allowed in factors)
                assert all(draw[2*j] == draw[2*j+1] for j in range(21*cut))
                completions += 1
                projected += len(conditions)
                for lit in inventory.crossing:
                    signs[lit < 0, x[abs(lit)]] += 1
    assert len(signs) == 4
    for bad in ((0,)*41, (1,)+(0,)*41, (0,)*42):
        try:
            round_given_prefix(((1, 2, 3),), bad)
        except ValueError:
            continue
        raise AssertionError("an inconsistent prefix was accepted")
    return sparse, comparisons, projected, completions, sum(signs.values())


def construction_controls():
    cases = [((1, -2, 3),), ((-1, 2, 3), (4, 6, -5)), ((1, 2, 3),)*2]
    built = printed = forced = 0
    for alpha in (F(3, 4), F(2, 3), F(17, 32), F(9, 10)):
        for rows in cases:
            inst = padded_prefix(rows, alpha)
            m, s = len(inst.old), len(rows)
            assert m % 32 == 0 and F(inst.cut, len(inst.clauses)) == alpha
            assert inst.clauses[:m//32] == ((inst.switch,)*3,)*(m//32)
            assert inst.old[:inst.core] == rows*inst.repeats and len(variable_components(inst.old)) == 1
            core_names = {abs(i) for row in rows for i in row}
            counts = Counter(i for row in inst.old[inst.core:] for i in row)
            assert max(counts.values()) <= 2 and all(counts[v] == 1 for v in core_names & counts.keys())
            assert all(len(set(row)) == 3 for row in inst.old[inst.core:])
            tail = tail_inventory(inst.clauses, inst.cut)
            assert len(tail.crossing) == 1+len(variable_components(rows)) and -inst.switch in tail.crossing
            assert set(tail.crossing)-{-inst.switch} == core_names & counts.keys()
            assert tail.triples == 2*(m-inst.core) and set(tail.crossing)-{-inst.switch} <= core_names
            # Set the added path vertices to one. This works for every old word on either promise.
            for xyz in product((0, 1), repeat=len(core_names)):
                assignment = dict(zip(sorted(core_names), xyz)) | dict.fromkeys(counts.keys()-core_names, 1)
                assert direct_loss(inst.old, assignment) == inst.repeats*direct_loss(rows, assignment)
            built += 1
            forced += len(tail.crossing)
            if alpha == F(3, 4):
                assert m == 256*s and inst.cut == 390*s
                seen = set()
                for scope, allowed in formula_tables(inst.clauses):
                    assert not seen.intersection(scope) and min(scope) >= 0 and max(scope) < 42*len(inst.clauses)
                    seen.update(scope)
                    printed += 1
            k = 42*len(inst.clauses)
            assert F(k, 200)+inst.core+3*s+1-89*(24*(m//32)-len(tail.crossing)) < -64*m
    assert (65*F(33, 65)-1)/64 == F(1, 2)
    # Uniform lower margin at all admitted fractions, including the extra bit for a YES verifier event.
    assert 89*(F(3, 4)-F(2, 256))-(1+F(3, 256)+F(1, 256))-F(42*65, 32*200) > 64
    return built, printed, forced


def native_completion():
    body, rows, chunks = scattered()
    sums = literal_syndrome_masses(body, rows, chunks)
    free = ParityStage(body.stage, {}, 2)
    edges = free.scopes[:3]
    rng = Random(99137)
    comparisons = draws = union_draws = 0
    for allowed in (((0, 0), (1, 1)), ((0, 1), (1, 0)), ((0, 1), (1, 0), (1, 1))):
        tables = [((0, 2), allowed)]
        stages = []
        for bit in (0, 1):
            restricted = list(projected_round(tables, {0: bit}))
            conditions = [(tuple(edges[i] for i in scope), words) for scope, words in restricted]
            stage = DisjointParityStage(body.stage, conditions, 2)
            stages.append(stage)
            lower, upper = local_interval(stage, F(1, 8))
            total = sum(z for w, z in enumerate(sums) if (w & 1) == bit and (bit, w >> 2) in allowed)
            assert lower <= total <= upper <= F(9, 8)*lower
            comparisons += 1
            sampler = ParityPath(body, stage).prepare_sampler()
            for _ in range(2):
                ids, colors = sampler(rng)
                work = tuple(tuple(ids[v] for v in group) for group in body.work_ids)
                parents = tuple(ids[v] for v in body.parent_ids)
                tau = tuple(ids[v] for v in body.selector_ids)
                assert stage.allowed(work)
                assert stage.atom_weight(parents, (tau, work, colors)) == literal_weight(rows, stage.base, ids, colors)
                draws += 1
        sample_union = disjoint_stage_sampler(body, stages)
        ids, colors = sample_union(rng)
        work = tuple(tuple(ids[v] for v in group) for group in body.work_ids)
        assert sum(st.allowed(work) for st in stages) == 1
        assert len(colors) == len(rows)*(body.stage.base.spacer+1)
        union_draws += 1
    return comparisons, draws, union_draws


def chart_sectors(rows, qbits, rounding):
    inst = padded_prefix(rows)
    calibration = len(inst.old)//32
    tail = tail_inventory(inst.clauses, inst.cut)
    names = sorted({abs(lit) for row in rows for lit in row})
    with localcontext() as ctx:
        # The NO ratio differs from a power of two at relative order q^24.
        ctx.prec, ctx.Emin, ctx.Emax, ctx.rounding = 800, MIN_EMIN, MAX_EMAX, rounding
        q, one = D(1)/D(1 << qbits), D(1)
        u = positive_power(q, 24)
        result = []
        for y in (0, 1):
            total = D(0)
            for values in product((0, 1), repeat=len(names)):
                x = dict(zip(names, values)) | {inst.switch: y}
                factor = one
                for row in rows:
                    a, b, c = (x[abs(lit)] != (lit < 0) for lit in row)
                    factor *= (u if y and not a else one)+(u if not (b or c) else one)
                total += positive_power(q, tail.forced_ones(x))*positive_power(factor, inst.repeats)
            result.append(total*positive_power(u, calibration*(1-y)))
    return result


def corner_controls():
    corners = tuple(corner_clause(c, 0) for c in range(8))
    controls = []
    for yes, rows in ((False, corners), (True, (corners[1], *corners[1:]))):
        best = min(direct_loss(rows, dict(zip((1, 2, 3), z))) for z in product((0, 1), repeat=3))
        assert best == int(not yes)
        for bits in (89, 94):
            lo = chart_sectors(rows, bits, ROUND_FLOOR)
            hi = chart_sectors(rows, bits, ROUND_CEILING)
            good = int(yes)
            with localcontext() as ctx:
                ctx.prec, ctx.Emin, ctx.Emax = 800, MIN_EMIN, MAX_EMAX
                exponent = int((lo[good]/hi[1-good]).ln()/D(2).ln())
                ctx.rounding = ROUND_CEILING
                assert lo[good] > positive_power(D(2), exponent)*hi[1-good]
                ctx.rounding = ROUND_FLOOR
                assert hi[good] < positive_power(D(2), exponent+1)*lo[1-good]
            m = 256*len(rows)
            assert exponent > 64*m+F(42*65*m, 32*200)
            controls.append(exponent)
    return controls


def early_prefix_controls():
    cases = assignments = 0
    for q in (1, 2, 4, 17):
        m = 128*q
        c = m//8
        edges = 42*(2*m+m//32)
        cost = F(9*c, 2)+1
        assert F(edges, 200)+4*c-89*(24*(m//32)-cost) < -15*m
    for signs in product((-1, 1), repeat=6):
        rows = [tuple(signs[i]*v for i, v in enumerate((1, 2, 3))),
                tuple(signs[i+3]*v for i, v in enumerate((2, 3, 4)))]
        for crossing in ((), (1,), (-2, 4), (1, -2, 3, -4)):
            scores = []
            for z in product((0, 1), repeat=4):
                x = dict(zip((1, 2, 3, 4), z))
                scores.append(24*direct_loss(rows, x)+sum(x[abs(lit)] == (lit < 0) for lit in crossing)+1)
            assert F(sum(scores), len(scores)) == 3*len(rows)+F(len(crossing), 2)+1
            assert min(scores) <= F(9*len(rows), 2)+1
            assignments += len(scores)
            cases += 1
    return cases, assignments


def main():
    print("Sparse table masks, literal prefix masses, projected tables, tail words and crossing pins",
          printed_cases(Random(41964)), flush=True)
    print("Padded formula fixtures, printed tables and cut-variable checks", construction_controls(), flush=True)
    print("Clamped native masses and scored complete physical draws", native_completion(), flush=True)
    print("Certified floor log2 correct/wrong chart odds on the three-quarters corner controls", corner_controls(), flush=True)
    print("Early-prefix mean-cost controls and literal words", early_prefix_controls(), flush=True)


if __name__ == '__main__':
    main()
