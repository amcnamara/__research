"""Literal quantum tag oracles, exact Walsh amplitudes, stopped costs and posterior odds."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb
from random import Random

from check_sat_loss_at_five_row_junctions import literal_masks, loss
from coherent_sign_reads_for_a_hidden_witness import CoherentOutlierCorrection, PrintedTagOracle, TagInterrogation
from completing_balanced_physical_witnesses import affine_chain
from native_witness_weights_on_the_common_template import registered_error
from one_hidden_witness_and_latin_source_operations import OutlierCorrection, outlier_source, outlier_word
from passive_packet_perfect_sample import coin
from retained_witnesses_for_exact_balanced_completion import AffineWitnesses, partition_source


def sign(mask, tag):
    return -1 if (mask & tag).bit_count() % 2 else 1


def printed_amplitudes():
    base_sites, base, _ = affine_chain(1)
    total = Counter()
    for cells in range(3, 8):
        num = 1 << cells
        witnesses = [outlier_word(base_sites, cells, j) for j in range(num)]
        common = [w for w in range(1 << base_sites) if not loss(literal_masks(base), w)]
        for secret in range(num):
            _, rows = outlier_source(base_sites, base, cells, secret)
            masks = literal_masks(rows)
            assert all(not loss(masks, w) for w in common)
            assert [i for i, w in enumerate(witnesses) if not loss(masks, w)] == [secret]
            total['literal membership rows'] += (len(common)+num)*len(rows)
            for b in range(cells+1):
                scheme = TagInterrogation(cells, b)
                oracle = PrintedTagOracle(rows, len(base), base_sites)
                state = scheme.amplitudes(oracle)
                assert oracle.calls == b
                assert sum(a*a for a in state) == num*scheme.volume
                assert state[secret]**2 == num*scheme.volume*scheme.hit
                for guess, value in enumerate(state):
                    assert value == scheme.kernel((guess^secret).bit_count())
                total['literal circuit amplitudes'] += len(state)
                total['whole coherent query slots'] += oracle.calls
        for b in range(cells+1):
            scheme = TagInterrogation(cells, b)
            allowed = {mask for mask in range(num) if mask.bit_count() <= b}
            assert {scheme.unrank_mask(i) for i in range(scheme.volume)} == allowed
            for x, y in combinations(allowed, 2):
                assert sum(sign(x^y, tag) for tag in range(num)) == 0
                total['orthogonal frequency pairs'] += 1
    return dict(total)


def posterior_controls():
    rng = Random(39154)
    extremizers = strict = support_cases = 0
    for k in range(2, 8):
        n = 1 << k
        for b in range(k):
            circuit = TagInterrogation(k, b)
            masks = [m for m in range(n) if m.bit_count() <= b]
            base = [sum(sign(s, tag) for s in masks) for tag in range(n)]
            assert base[0] == circuit.volume
            assert max(map(abs, base[1:])) == comb(k-1, b)
            for trial in range(3):
                coefficients = [rng.randrange(-5, 6) for _ in masks]
                f = [sum(a*sign(mask, x) for mask, a in zip(masks, coefficients)) for x in range(n)]
                mass = sum(v*v for v in f)
                if mass:
                    assert sum(v != 0 for v in f) >= 1 << (k-b)
                    support_cases += 1
                for t in range(1, n):
                    d = t.bit_count()
                    rho = circuit.posterior_cap(d)
                    assert f[0]**2 <= rho*(mass-f[t]**2)
                    if trial == 0:
                        # Exact cropped-projector maximizer for reporting zero after rejecting t.
                        values = [(n-circuit.volume)*base[x]+base[t]*base[x^t] for x in range(n)]
                        assert values[0]**2 == rho*(sum(v*v for v in values)-values[t]**2)
                        assert (rho == 1) == (b == k-1)
                        extremizers += 1
                    strict += 1
            assert circuit.posterior_cap(1) == max(circuit.posterior_cap(d) for d in range(1, k+1))
        # Independent Fourier exclusion test for a function supported on a pair:
        # all forbidden frequencies must impose the same relative sign for a nonzero solution.
        for b in range(k):
            forbidden = [m for m in range(n) if m.bit_count() > b]
            for t in range(1, n):
                relative = {sign(m, t) for m in forbidden}
                assert (len(relative) == 1) == (b == k-1)
                support_cases += 1
    return extremizers, strict, support_cases


def correction_controls():
    controls = samples = strict_checks = 0
    rng = Random(20261129)
    sites, base, common_draw = affine_chain(1)
    size = AffineWitnesses(sites, base).size+1
    p = F(1, size)
    e = 3*p*p
    for k in (3, 4, 5, 6):
        for b, checks, infer in product(range(k+1), (0, 1), (False, True)):
            routine = CoherentOutlierCorrection(sites, k, size, b, checks, infer)
            h = F(sum(comb(k, j) for j in range(b+1)), 1 << k) if checks else F(0)
            if infer and b+checks >= k:
                h = F(1)
            assert h == routine.coverage
            run = min(F(1), p/h) if h else F(0)
            fill = (p-h)/(1-h) if h < p else F(0)
            from_guide = (1-run*h)*fill
            assert run*h+from_guide == p and from_guide/e == routine.guide_price(e)
            assert (1-run*h-from_guide)/(size-1) == p
            classical = OutlierCorrection(sites, k, size, b, checks)
            if infer:
                assert routine.guide_price(e) <= classical.guide_price(e)
            controls += 1
            for secret in range(1 << k):
                _, rows = outlier_source(sites, base, k, secret)
                oracle = PrintedTagOracle(rows, len(base), sites)
                star = outlier_word(sites, k, secret)
                tested = []
                def point_test(word):
                    tested.append(word)
                    return word == star
                def guide(r):
                    return star if coin(e, r) else common_draw(r)
                val = routine.draw(common_draw, guide, oracle, point_test, rng)
                assert val == star or val < (1 << sites) and not loss(literal_masks(base), val)
                assert oracle.calls <= b and len(tested) <= checks
                samples += 1
                if infer and checks and b == k-1:
                    oracle = PrintedTagOracle(rows, len(base), sites)
                    tested.clear()
                    assert routine.inspect(oracle, point_test, rng) == star
                    assert oracle.calls == k-1 and len(tested) == 1
                    strict_checks += 1
    return controls, samples, strict_checks


def growing_prints():
    rng = Random(237)
    results = []
    fixtures = []
    base_n, base, _ = affine_chain(11)
    fixtures.append((base_n, base, 84))
    for primary in (12, 24, 48, 96, 192):
        n, clauses = partition_source(primary, Random(primary))
        fixtures.append((n, clauses, n))
    checks = 0
    for n, base, k in fixtures:
        code = AffineWitnesses(n, base)
        d = len(code.basis)
        p = F(1, code.size+1)
        e = (d+1)*p*p
        b = k//3
        routine = CoherentOutlierCorrection(n, k, code.size+1, b)
        classical = OutlierCorrection(n, k, code.size+1, b, 1)
        assert routine.guide_price(e) == 0 and classical.guide_price(e) > 0
        threshold = next(i for i in range(b+1) if sum(comb(k, j) for j in range(i+1))*p.denominator >= 1 << k)
        tag = rng.getrandbits(k)
        sites, rows = outlier_source(n, base, k, tag)
        raw = outlier_word(n, k, tag)
        masks = literal_masks(rows)
        assert not loss(masks, raw)
        assert all(not loss(masks, code.uniform(rng)) for _ in range(5))
        assert loss(masks, outlier_word(n, k, tag^1)) == 1
        checks += 7*len(rows)
        padded = sites+2
        registers = padded+1+9*comb(padded, 3)
        program = 48*comb(registers+2, 3)
        _, eta = registered_error(program, 1)
        assert eta < F(1, 1024)
        results.append((k, d, threshold, (classical.guide_price(e).numerator
                                        //classical.guide_price(e).denominator).bit_length()-1))
    return results, checks


if __name__ == "__main__":
    print("normalized circuit and literal source controls", printed_amplitudes(), flush=True)
    print("sharp posterior vectors, inequalities and support tests", posterior_controls(), flush=True)
    print("exact stopping budgets, actual corrected draws, two-suffix identifications",
          correction_controls(), flush=True)
    print("printed tag size, base dimension, first zero-guide query, classical guide log floor; rows",
          growing_prints(), flush=True)
