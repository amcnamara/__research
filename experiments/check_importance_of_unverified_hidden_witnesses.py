"""Independently price reveal/guess allocations and exercise named orientation completion."""

from fractions import Fraction as F
from functools import lru_cache
from math import comb
from random import Random
from types import SimpleNamespace

from check_sat_loss_at_five_row_junctions import literal_masks, loss
from check_xor_output_parity_path import small
from coherent_sign_reads_for_a_hidden_witness import PrintedTagOracle, TagInterrogation
from completing_balanced_physical_witnesses import BalancedMaxima, GrowingParityStage, affine_chain
from importance_of_unverified_hidden_witnesses import PreservedReportOrientations, UnverifiedTagProposal
from native_witness_weights_on_the_common_template import registered_error
from one_hidden_witness_and_latin_source_operations import outlier_source, outlier_word
from passive_packet_perfect_sample import coin
from physical_bias_on_sparse_matching_chains import prepare_physical_draw


def cost_at(p, h, reveal, guess):
    common, correct = 1-reveal-guess, reveal+h*guess
    if common > 0 and correct > 0:
        return (1-p)**2/common+p**2/correct
    return None


def allocation_checks():
    trials = endpoints = interior = 0
    for k in range(2, 8):
        for b in range(k+1):
            circuit = TagInterrogation(k, b)
            for common in (2, 4, 9):
                p, h = F(1, common+1), circuit.hit
                e = p*p
                for z in (F(0), p/16, p/3, 3*p/4, p, 2*p):
                    policy = UnverifiedTagProposal(1, circuit, common, e, z/e)
                    a, c = policy.moment_parts()
                    for i in range(9):
                        reveal = z*i/8
                        for j in range(17):
                            q = cost_at(p, h, reveal, (1-reveal)*j/16)
                            if q is not None:
                                assert q >= a and (q-a)**2 >= c*c*h
                                trials += 1
                    lo, hi = F(0), F(1)
                    for _ in range(30):
                        mid = (lo+hi)/2
                        if policy.guess_above(mid):
                            lo = mid
                        else:
                            hi = mid
                    r = policy.reveal
                    q = cost_at(p, h, r, (1-r)*(lo+hi)/2)
                    lower, upper = policy.moment_interval(60)
                    assert q is not None and lower <= q <= upper+F(1, 1 << 24)
                    if policy.use_guesses:
                        interior += 1
                    else:
                        endpoints += 1
    return trials, interior, endpoints


def printed_proposals():
    sites, base, common = affine_chain(1)
    rng = Random(628143)
    counts = [0]*3
    observed = 0
    for k in (3, 5):
        for tag in range(1 << k):
            _, rows = outlier_source(sites, base, k, tag)
            masks = literal_masks(rows)
            star = outlier_word(sites, k, tag)
            for b in range(k+1):
                circuit = TagInterrogation(k, b)
                for mean in (0, 1, 4):
                    p, e = F(1, 5), F(1, 16)
                    rule = UnverifiedTagProposal(sites, circuit, 4, e, mean)
                    def guide(r):
                        nonlocal observed
                        observed += 1
                        return star if coin(e, r) else common(r)
                    oracle = PrintedTagOracle(rows, len(base), sites)
                    word = rule.draw(common, guide, oracle, rng)
                    if word < 1 << sites:
                        assert loss(masks, word) == 0
                        counts[0] += 1
                    elif word == star:
                        assert loss(masks, word) == 0
                        counts[1] += 1
                    else:
                        assert loss(masks, word) >= 1
                        counts[2] += 1
                    assert oracle.calls <= b and rule.reveal/e <= mean
                    if rule.reveal == p:
                        assert rule.moment_parts() == (1, 0)
    assert min(counts) > 0 and observed > 0
    return counts, observed


class BranchRandom(Random):
    def __init__(self, seed, fair, m):
        super().__init__(seed)
        self.fair, self.first, self.m = fair, True, m

    def getrandbits(self, k):
        if self.first:
            self.first = False
            assert k == self.m
            return int(not self.fair)
        return super().getrandbits(k)


def physical_controls():
    maxima = BalancedMaxima(1, [(1,)])
    labels = 0
    for word in (0, 1):
        draw = PreservedReportOrientations(maxima, lambda rng: word).prepare_label_sampler(None)
        for seed in range(4):
            value = draw(BranchRandom(8449+seed, False, maxima.m))
            assert len(value) == maxima.width and maxima.original_word(value) == word
            assert maxima.is_maximum(value) == bool(word)
            labels += 1
    body, rows = small(2, {})
    seen = []
    mini = SimpleNamespace(m=4, width=3, n=1, formula=[(1,)], draw=lambda word, rng: bytes((1, 0, word)))

    @lru_cache(maxsize=2)
    def stage(endpoint):
        return GrowingParityStage(body.stage, {(0, 1): endpoint}, copies=2)

    def fixed(label):
        seen.append(label)
        return stage(label[2])

    for word in (0, 1):
        law = PreservedReportOrientations(mini, lambda rng: word)
        draw = prepare_physical_draw(law, fixed, body)
        for i in range(8):
            fair = i % 4 == 0
            bits, colors = draw(BranchRandom(9206+8*word+i, fair, 4))
            assert set(bits) == {abs(v) for row in rows for v in row}
            assert len(colors) == (body.stage.base.spacer+1)*len(rows) and set(colors) <= {0, 1, 2}
            assert seen[-1][2] == bits[4]^bits[9]
            if not fair:
                assert seen[-1][2] == word
    return maxima.m, maxima.width, labels, len(seen)


def full_weight_tables():
    atoms = comparisons = 0
    for k in (2, 3, 4):
        num, common = 1 << k, 4
        p, e = F(1, common+1), F(1, 20)
        width = 4*(num+common)
        nu, delta, osc = F(1, 64), F(1, 1 << 30), F(101, 100)
        for b in range(k+1):
            circuit = TagInterrogation(k, b)
            for mean in (0, 1, 3):
                rule = UnverifiedTagProposal(1, circuit, common, e, mean)
                z = rule.reveal
                lo, hi = F(0), F(1)
                for _ in range(24):
                    mid = (lo+hi)/2
                    if rule.guess_above(mid):
                        lo = mid
                    else:
                        hi = mid
                guess = (1-z)*(lo+hi)/2
                for secret in range(num):
                    law = {}
                    star = common+secret
                    for x in range(common+num):
                        q_raw = ((1-z-guess)/common if x < common else
                                 z*int(x == star)+guess*F(circuit.kernel(((x-common)^secret).bit_count())**2,
                                                         num*circuit.volume))
                        valid = x < common or x == star
                        for filling in range(4):
                            ismax = valid and filling < 2
                            weight = 1+F((x+filling) % 5, 400) if ismax else delta/(2*width)
                            direct = F(int(ismax), 2) if valid else F(filling == 2)
                            law[x, filling] = weight, nu/width+(1-nu)*q_raw*direct
                    total = sum(w for w, _ in law.values())
                    assert sum(q for _, q in law.values()) == 1
                    cost = F(0)
                    for (x, filling), (weight, q) in law.items():
                        share = F(1+(x+filling) % 5, 7)
                        for conditional in (share, 1-share):
                            cost += (weight*conditional/total)**2/(q*conditional)
                            atoms += 1
                    witness_cost = cost_at(p, circuit.hit, z, guess)
                    lower = rule.moment_interval(48)[0]/(osc+delta/(2*(common+1)))**2
                    assert lower <= cost <= osc**2*witness_cost/(1-nu)+width*delta**2/nu
                    comparisons += 1
    return atoms, comparisons


def separated_budgets():
    rng = Random(664811)
    records = []
    for d in (12, 24, 48, 96, 192):
        n, base, common = affine_chain(d-1)
        k = 7*d
        b = k//4
        p = F(1, (1 << d)+1)
        e = (d+1)*p*p
        circuit = TagInterrogation(k, b)
        proposal = UnverifiedTagProposal(n, circuit, 1 << d, e, 0)
        h = circuit.hit
        lo, hi = proposal.moment_interval(k+10)
        assert p*p < h < p and 1 <= lo <= hi
        price = (p-h)/e
        classical_hit = F(1, 1 << (k-b))
        classical_lower = p*p/classical_hit
        tag = rng.getrandbits(k)
        sites, rows = outlier_source(n, base, k, tag)
        masks = literal_masks(rows)
        assert not loss(masks, outlier_word(n, k, tag)) and not loss(masks, common(rng))
        assert loss(masks, outlier_word(n, k, tag^1)) == 1
        registers = sites+3+9*comb(sites+2, 3)
        program = 48*comb(registers+2, 3)
        _, eta = registered_error(program, 1)
        assert eta < F(1, 1 << 20)
        inverse_excess = 1/(hi-1)
        tiny = F(1, 1 << 150)
        assert program >= 152
        full_upper = hi/((1-2*eta)*(1-tiny))+tiny
        classical_full_lower = classical_lower*((1-eta)/(1+tiny))**2
        if d == 192:
            assert full_upper < 1+F(1, 1 << 61)
            assert classical_full_lower > 1 << 623 and price > 1 << 184
        full_inverse_excess = 1/(full_upper-1)
        records.append((k, b, (price.numerator//price.denominator).bit_length()-1,
                        (classical_lower.numerator//classical_lower.denominator).bit_length()-1,
                        (inverse_excess.numerator//inverse_excess.denominator).bit_length()-1,
                        (full_inverse_excess.numerator//full_inverse_excess.denominator).bit_length()-1,
                        len(rows)))
    return records


if __name__ == "__main__":
    print("feasible mean allocations, interior cases and endpoint cases", allocation_checks(), flush=True)
    print("common, correct active and incorrect active raw draws; actual guide calls", printed_proposals(), flush=True)
    print("actual indexed program size, width, preserved full orientations, complete miniature lifts",
          physical_controls(), flush=True)
    print("finite positive microscopic atoms and two-sided moment comparisons", full_weight_tables(), flush=True)
    print("tag size, quarter cap, guide and classical log floors, raw and full excess exponents, literal rows",
          separated_budgets(), flush=True)
