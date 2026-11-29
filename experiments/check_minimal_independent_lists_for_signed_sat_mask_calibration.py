"""Symbolic gauge checks, finite slice ranks, and fixed-weight calls on named native prints."""

from fractions import Fraction as F
from functools import reduce
from itertools import combinations
from operator import or_, xor
from random import Random

from calibrating_cold_sat_masks_with_minimal_independent_lists import (
    calibration_blueprint, corrected_cold_mask_bit, odd_mask_circuit, take_bits,
)
from check_integer_prefix_forecasts_and_cold_tag_correction import exact_probability
from check_local_detailed_balance_on_withheld_sat_parities import received_complete_cut
from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import transformed
from overlapping_matching_error_patches import dependencies, indices
from reading_a_named_boolean_word_from_four_residue_star_sums import SignedFourChecks
from recovering_signed_five_row_paths import recover_printed_junctions
from sign_balanced_prefixes_for_odd_star_gibbs_marginals import odd_target


WEIGHT = F(1, 256)
BIAS = F(255, 257)


def symbolic_check(rows, universe, width=60):
    """Check reactions of all target masks to *every* formal input tag at once."""
    plan = calibration_blueprint(rows, universe, width=width)
    odd = odd_mask_circuit(universe, width)
    base = odd[0]
    pivot = take_bits(base, 1)
    extra = take_bits(universe ^ base, 1)
    circuits = set().union(*plan.values())
    for circuit in circuits:
        assert all(v.bit_count() == width and v & ~universe == 0 for v in circuit)
        assert dependencies(circuit) == ((1 << len(circuit))-1,)
        assert len(circuit) <= len(odd)
        if universe.bit_count() >= 3*width//2:
            assert len(circuit) == 3
            assert all((a & b).bit_count() == width//2 for a,b in combinations(circuit,2))
    for row, queries in plan.items():
        form = set()
        for circuit in queries:
            form.symmetric_difference_update(circuit)
        expected = {row}
        for j in indices(row & ~pivot):
            bit = 1 << j
            if bit & base:
                expected.symmetric_difference_update((base ^ bit ^ extra, base ^ pivot ^ extra))
            else:
                expected.symmetric_difference_update((base, base ^ pivot ^ bit))
        assert form == expected
    return len(plan), len(circuits)


def full_ranks():
    total, classes = 0, 0
    for width, sites in ((4, 5), (4, 6), (4, 7), (4, 8), (6, 7), (6, 8), (6, 9), (6, 10)):
        rows = [sum(1 << i for i in group) for group in combinations(range(sites), width)]
        n = len(rows)
        universe = (1 << sites)-1
        plan = calibration_blueprint(rows, universe, width=width)
        reads = set().union(*plan.values())
        pos = {v:j for j,v in enumerate(rows)}
        checks = [sum(1 << pos[v] for v in c) for c in reads]
        assert len(checks)-len(dependencies(checks)) == n-sites+1
        symbolic_check(rows, universe, width)
        if sites == 6 and width == 4:
            triangles = [sum(1 << pos[v] for v in (a,b,a^b)) for a,b in combinations(rows, 2)
                         if a^b in pos and pos[a^b] > pos[b]]
            gauges = {sum(((v & z).bit_count()%2) << j for j,v in enumerate(rows))
                      for z in range(1 << sites)}
            assert len(gauges) == 1 << (sites-1)
            for tags in range(1 << n):
                distance = min((tags ^ g).bit_count() for g in gauges)
                rejected = sum((tags & c).bit_count()%2 for c in triangles)
                assert (distance == 0) == (rejected == 0)
                assert rejected*n <= 3*distance*len(triangles)
                assert distance*len(triangles) <= 1073*rejected*n
                classes += 1
        total += len(checks)
    return total, classes


def site_sizes():
    rng = Random(301)
    targets = comparisons = 0
    for n in (*range(61, 91), 100, 118, 120, 150, 400):
        names = rng.sample(range(2*n+7), n)
        universe = sum(1 << i for i in names)
        odd = odd_mask_circuit(universe)
        g = len(odd)
        assert g*(n-60) >= n and (g-2)*(n-60) < n
        assert dependencies(odd) == ((1 << g)-1,)
        for circuit_len in range(1, g, 2):
            assert circuit_len*(n-60) < n
        rows = list(odd)+[sum(1 << i for i in rng.sample(names, 60)) for _ in range(16)]
        count, checks = symbolic_check(rows, universe)
        targets += count
        comparisons += checks
    assert BIAS**60 > F(3,5)
    return targets, comparisons


def received_star_list(scopes, decorated, rng):
    sites = {v:j+1+len(scopes) for j,v in enumerate(indices(reduce(or_, scopes)))}
    clauses = []
    for pivot, scope in enumerate(scopes, 1):
        exterior = [sites[v] for v in indices(scope)]
        # One negative exterior slot makes the target zero before the hidden site gauge.
        exterior[0] = -exterior[0]
        clauses.extend((pivot if j < 15 else -pivot, exterior[2*j], exterior[2*j+1])
                       for j in range(30))
    packets = print_native(clauses, decorated)[2]
    printed, _ = transformed([clause for packet in packets for clause in packet], rng)
    ordinary, kind, _ = recover_printed_junctions(printed)
    named = SignedFourChecks(ordinary)
    pos = {v:j for j,v in enumerate(named.sites)}
    rows = [sum(1 << pos[abs(v)] for v in named.slots[p]) for p in named.pivots]
    signs = odd_target(named.model.rows, named.pivots)
    assert kind == decorated and dependencies(rows) == ((1 << len(scopes))-1,)
    return len(printed), rows, signs


class TaggedChannel:
    def __init__(self, rng):
        self.tags = {}
        self.rng = rng
        self.prior = None
        self.marked = None
        self.calls = 0

    def tag(self, mask):
        if mask not in self.tags:
            self.tags[mask] = self.rng.randrange(2)
        return self.tags[mask]

    def __call__(self, prior, mark, weight, rng):
        assert weight == WEIGHT
        if prior is not self.prior or mark != self.marked:
            rows = tuple(v for v,_ in prior)
            assert dependencies(rows + (mark,)) == ((1 << (len(prior)+1))-1,)
            shifted_parity = self.tag(mark) ^ reduce(xor, (rhs ^ self.tag(v) for v,rhs in prior), 0)
            prob = (1 - (-1)**shifted_parity * BIAS**len(prior))/2
            # Unconditional probability error below the final and calibration allowances.
            self.prob = min(F(1), max(F(0), prob+F(1,2000)))
            self.prior, self.marked = prior, mark
            self.numerator, self.denominator = self.prob.as_integer_ratio()
        self.calls += 1
        self.last = int(rng.randrange(self.denominator) < self.numerator)
        return self.last


def literal_controls():
    rng = Random(64208)
    report = []
    for decorated in (False, True):
        for family in ("triangle", "61 names", "complete cut"):
            if family == "complete cut":
                size, rows, signs = received_complete_cut(decorated, rng)
            else:
                n = 90 if family == "triangle" else 61
                size, rows, signs = received_star_list(odd_mask_circuit((1 << n)-1), decorated, rng)
            records = tuple((v, (signs >> j) & 1) for j,v in enumerate(rows[:-1]))
            mark = rows[-1]
            universe = reduce(or_, rows)
            _, distinct = symbolic_check(rows, universe)
            exact = exact_probability(records, mark, WEIGHT)
            channel = TaggedChannel(rng)
            result = corrected_cold_mask_bit(records, mark, channel, rng, failure_bits=6)
            corrected = 1-channel.prob if result != channel.last else channel.prob
            assert abs(corrected-exact) <= F(1, 2000)
            assert channel.calls == distinct*(1+16*(6+(distinct-1).bit_length()))+1
            report.append((family, size, universe.bit_count(), distinct, channel.calls))
    return report


if __name__ == "__main__":
    print("Full-slice spanning circuits and exhaustive taggings", full_ranks(), flush=True)
    print("Prescribed masks and symbolic circuits across real site counts", site_sizes(), flush=True)
    print("Named corrected controls (family, rows, sites, probes, bit reads)", literal_controls())
