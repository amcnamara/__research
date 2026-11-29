"""Erasure, entropy, cold generalization and literal physical Gibbs comparators."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from math import comb, log
from random import Random

from basis_reliability_for_signed_star_interference import sparse_native_preimage
from canceling_unobserved_star_components_in_activity_polynomials import compress
from check_flattening_dense_sums_on_repeated_signed_triangles import ring_of_triangles
from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import transformed
from decoding_short_star_syndromes_for_phase_pair_products import ShortStarReader, row_sum
from dispersed_preparation_on_sparse_signed_star_profiles import (
    erasure_fidelity, small_gibbs_word, trace_flips, tree_partition,
)
from reading_a_named_boolean_word_from_four_residue_star_sums import SignedFourChecks
from recovering_signed_five_row_paths import recover_printed_junctions
from shortened_currents_and_sampled_star_equations import near_square_sample
from sign_balanced_prefixes_for_odd_star_gibbs_marginals import odd_target
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word
from synthesizing_pauli_clause_updates import parity


def first_false_flip():
    rows = [(1 << 60)-1]
    for i in range(56):
        rows.append((1 << i) | (((1 << 59)-1) << (60+59*i)))
    fault = (1 << 57)-2
    syndrome = row_sum(rows, fault)
    corrected, leftover, trace = trace_flips(rows, syndrome, 56)
    assert corrected == fault and not leftover and trace[0] == 0 and trace.count(0) == 2
    assert ShortStarReader(rows, 60+59*56).peel(syndrome) == (fault, 0)
    touched = set(i for i in range(57) if fault & (1 << i))
    for i in trace:
        union = 0
        for j in touched:
            union |= rows[j]
        if i not in touched:
            assert (rows[i] & union).bit_count() >= 56
            touched.add(i)
    return len(trace), len(touched)-fault.bit_count()


def fidelity_tests(rng):
    checked = 0
    smallest = F(1)
    for n in range(3, 9):
        rows = [rng.randrange(1, 1 << min(n, 5)) for _ in range(n)]
        for amp in (F(1, 100), F(1, 8), F(1, 3)):
            for h in (0, rng.getrandbits(n), (1 << n)-1):
                fidelity, error, collisions = erasure_fidelity(rows, h, amp)
                smallest = min(smallest, fidelity)
                assert 0 <= error <= 1 and 0 <= fidelity <= 1 and collisions >= 0
                checked += 1
    return checked, float(smallest)


def entropy(counts):
    total = sum(counts)
    return -sum((v/total)*log(v/total) for v in counts if v)


def entropy_tests(rng):
    checked = 0
    for n in range(3, 9):
        for _ in range(6):
            rows = [rng.randrange(1, 1 << n) for _ in range(n+2)]
            groups = [[i] for i in range(len(rows))]
            if rows[0] != rows[1]:
                groups = [[0, 1]] + groups[2:]
            signs = rng.getrandbits(len(rows))
            counts = defaultdict(int)
            site_masses = []
            for x in range(1 << n):
                y = sum(parity(row & x) << i for i, row in enumerate(rows))
                mass = 3**(len(rows)-(y ^ signs).bit_count())
                counts[y] += mass
                site_masses.append(mass)
            overlap = Counter()
            group_entropy = 0.0
            for g in groups:
                marginal = Counter()
                scopes = 0
                for i in g:
                    scopes |= rows[i]
                overlap.update(v for v in range(n) if (scopes >> v) & 1)
                for y, mass in counts.items():
                    marginal[compress(y, g)] += mass
                group_entropy += entropy(marginal.values())
            deficit = n*log(2)-entropy(site_masses)
            optimum = min((y ^ signs).bit_count() for y in counts)
            assert deficit <= log(3)*(len(rows)/2-optimum)+1e-10
            assert len(rows)*log(2)-group_entropy <= max(overlap.values())*deficit+1e-10
            # A deterministic layout index costs exactly its entropy in conditional deficit.
            indexed = [[], [], []]
            for x, mass in enumerate(site_masses):
                indexed[x % 3].append(mass)
            totals = [sum(group) for group in indexed]
            cost = sum((weight/sum(totals))*(n*log(2)-entropy(group))
                       for weight, group in zip(totals, indexed, strict=True))
            assert abs(cost-deficit-entropy(totals)) < 1e-10
            checked += 1
    for depth in range(3, 9):
        tree = defaultdict(list)
        for v in range(2, 2**depth):
            tree[v//2].append(v)
            tree[v].append(v//2)
        leaves = set(range(2**(depth-1), 2**depth))
        for cap in range(1, min(12, len(leaves))):
            parts = tree_partition(tree, leaves, cap)
            assert set.union(*parts) == leaves and sum(map(len, parts)) == len(leaves)
            assert len(parts)-1 <= len(leaves)//cap and all(len(c) < 2*cap for c in parts)
    return checked


def constants_and_cold_restriction():
    cap = 128
    delta = 60*(cap-1)
    u = F(1, 32768)
    emax = F(271829, 100000)
    assert emax*delta*u < F(633, 1000)
    assert 2*emax*delta/(65534) < F(633, 1000)
    assert 59*cap*u < F(231, 1000)
    mar = (1-1/(1.04*.9999))*log(2)-128*log(32769/32767)-.02*log(2)
    assert mar > .0048
    assert (1-1/59522)*log(2)-3571320*log(32769/32767)/400-.02*log(2) > .13
    w = F(1, 256)
    q = F(51, 100) + F(49, 100)*w
    # A rational certificate for a .002 per-name annealed gain with pruning.
    # 26/25 times (1/10000+1/2000000) < 1/9000.
    assert F(26, 25)*(F(1, 10000)+F(1, 2000000)) < F(1, 9000)
    assert (q.numerator**26*2**25*1000**25)**9000*256**25 < (q.denominator**26*998**25)**9000
    margin = -log(2)-1.04*(log(float(q))+.0001005*log(256))
    assert margin > .0026
    for m in range(1, 9):
        for n in range(m, 13):
            right = n//2
            average = sum(comb(n-right, e)*comb(right, m-e)*w**e for e in range(m+1))/comb(n, m)
            assert average <= (F(right, n)+(1-F(right, n))*w)**m
    return mar, margin


def physical(rng, decorated):
    packets = print_native(ring_of_triangles(3, (18,)*3), decorated)[2]
    hidden, _ = transformed([r for packet in packets for r in packet], rng)
    old, kind, mapping = recover_printed_junctions(hidden)
    checks = SignedFourChecks(old)
    name = {v:i for i, v in enumerate(checks.sites)}
    rows = [sum(1 << name[abs(v)] for v in checks.slots[p]) for p in checks.pivots]
    h = odd_target(checks.model.rows, checks.pivots)
    _, keep = near_square_sample(rows, len(name), rng)
    sparse = [rows[i] for i in keep]
    target = compress(h, keep)
    records = []
    for w in (F(32767, 32769), F(1, 256)):
        high, y, table = small_gibbs_word(sparse, target, len(name), w, rng)
        assert len(table) == 64 and len(keep) == 141
        native, raw, edits = sparse_native_preimage(checks, rows, high)
        _physical_word(hidden, old, kind, mapping, raw, native)
        assert edits <= 6 and 32*native < 90*len(rows)
        miss = sum(((z ^ target) & 1)*mass for z, mass in table.items())
        records.append((float(F(miss, sum(table.values()))), (y ^ target).bit_count(), edits, native))
    return len(hidden), len(keep), records


if __name__ == "__main__":
    rng = Random(431280)
    print("Sixty-slot false-first correction, total flips and added rows", first_false_flip(), flush=True)
    print("Coherent overlap, signed collision and erasure checks", fidelity_tests(rng), flush=True)
    print("Exact small-law entropy overlap comparisons", entropy_tests(rng), flush=True)
    print("Tree information slack and cold restriction exponent", constants_and_cold_restriction(), flush=True)
    for decorated in (False, True):
        print("Hidden physical, retained count, hot/cold mismatch, sampled loss, edits and native score",
              physical(rng, decorated), flush=True)
