"""Restricted endpoint contractions for a free-copy event in the augmented physical ring."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from math import isqrt

from fixed_strength_port_window import new_controls, new_segment, open_old_word
from interior_selector_marginal import W, bridge, mul
from one_port_log_odds_sum import BITS, add, full_weight, packet, site, trace, transition
from passive_clause_packet_controls import truths
from sampler_local_views import mgg_edges
from two_block_raw_spin_search import loss, private_ports


def zero():
    return [[0]*3 for _ in range(3)]


def restricted_tables():
    # Both values of the first free center and its private port occur on perfect
    # words of this source; failures of the two implications are retained.
    one, owners = private_ports(((1, 2), (2,)), 2)
    width = 2 + len(owners)
    clauses = one + [tuple(v+width if v > 0 else v-width for v in row) for row in one]
    groups = defaultdict(lambda: defaultdict(zero))
    closed_groups = defaultdict(int)
    by_mask = defaultdict(list)
    for raw in product(BITS, repeat=2*width):
        mask = raw[2:width]
        free = raw[width:]
        label = (int(loss(free, one) > 0), free[0], free[2])
        by_mask[mask].append((raw, label))
        groups[mask][label] = add(groups[mask][label], open_old_word(raw, clauses))
        # Independent backward transfer sums every old selector, gate, reward
        # and ternary spin at this word before aggregating the free-copy event.
        closed_groups[mask, label] += full_weight(raw, clauses, True)
    minima = {p: min(loss(c+p, one) for c in product(BITS, repeat=2)) for p in groups}
    for p, labels in groups.items():
        assert (0, 1, 1) in labels and (0, 0, 0) in labels and (1, 0, 1) in labels
        for q, cost in minima.items():
            assert abs(minima[p]-cost) <= 2*sum(i != j for i, j in zip(p, q))
        for label, old in labels.items():
            assert trace(mul(old, bridge(1))) == closed_groups[p, label]
    return clauses, groups, closed_groups, by_mask


def direct_spliced_weight(raw, clauses, segment):
    """Backwards contraction across all sites with the inserted segment at closure."""
    sites = [('pin', (v,)) for v in raw] + [('gate', truths(row, raw)) for row in clauses]
    sites += [('idle', ())]*((isqrt(len(sites)-1)+1)**2-len(sites))
    total = 0
    for first in BITS:
        new_and_probe = mul(mul(segment, bridge(1)), packet((first,), probe=True))
        suffix = [mul(packet((int(not last or first), int(not first or last))), new_and_probe)
                  for last in BITS]
        for kind, vals in reversed(sites[1:]):
            suffix = [add(*(mul(transition(kind, vals, t, u), suffix[u]) for u in BITS))
                      for t in BITS]
        total += trace(mul(site(*sites[0], first), suffix[first]))
    return total


def event_transfers():
    clauses, groups, old_weights, by_mask = restricted_tables()
    connector = bridge(1)
    lo, hi = W-1, W+2
    low = F(lo**2, hi)
    span = F(hi, lo)**3
    # These are the actual four-endpoint acceptance probabilities after summing
    # only the interiors of the two bridges connecting the old and new segments.
    endpoint = list(product(range(3), repeat=4))
    acceptance = {(u, v, s, t): low*connector[v][u]/(connector[v][s]*connector[t][u])
                  for u, v, s, t in endpoint}
    direct = transfers = 0
    augmented_region = defaultdict(int)
    corrected_region = defaultdict(F)
    reference_region = defaultdict(F)
    # In addition to the loss event itself read two different bits of the
    # surviving copy. These checks see changes in the residual law at fixed mask.
    for word in product(BITS, repeat=5):
        mask = word[:2]+word[4:]
        controls = new_controls(word, mgg_edges(2), repeats=1, coupling=1, field_copies=2)
        segment = new_segment(controls, connector)
        segment_mass = sum(map(sum, segment))
        new_by_label = {}
        for label, old in groups[mask].items():
            new = trace(mul(mul(mul(old, connector), segment), connector))
            corrected = sum(old[u][v]*connector[v][s]*segment[s][t]*connector[t][u]*acceptance[u,v,s,t]
                            for u,v,s,t in endpoint)
            underlying = old_weights[mask, label]*segment_mass
            assert corrected == low*underlying
            assert new/span <= corrected <= new
            new_by_label[label] = new
            augmented_region[label] += new
            corrected_region[label] += corrected
            reference_region[label] += underlying
        for k in range(3):
            old_numerator = sum(old_weights[mask, key] for key in new_by_label if key[k])
            old_total = sum(old_weights[mask, key] for key in new_by_label)
            new_numerator = sum(w for key, w in new_by_label.items() if key[k])
            new_total = sum(new_by_label.values())
            old_odds = F(old_numerator, old_total-old_numerator)
            new_odds = F(new_numerator, new_total-new_numerator)
            assert old_odds/span <= new_odds <= old_odds*span
            transfers += 1
        if word in ((1, 1, 1, 1, 1), (1, 0, 0, 1, 0), (0, 0, 0, 0, 1)):
            # Sum actual free-copy failures jointly with a prescribed center
            # and port. This trace does not use the aggregated endpoint tables.
            target = (1, 0, 1)
            selected = [r for r, key in by_mask[mask] if key == target]
            amount = sum(direct_spliced_weight(r, clauses, segment) for r in selected)
            assert 0 < amount == new_by_label[target] < sum(new_by_label.values())
            direct += len(selected)
    # Acceptance restores each old conditional, and weights the different masks
    # by their own open-segment mass. Check all observed residual event cells.
    for key, mass in corrected_region.items():
        assert F(mass, sum(corrected_region.values())) == F(reference_region[key], sum(reference_region.values()))
        assert augmented_region[key]/span <= mass <= augmented_region[key]
    return sum(map(len, by_mask.values())), direct, transfers, len(corrected_region)


def constants():
    # All ratio estimates use only rational bounds. Lambda <= 2^-96
    # already suffices for these small errors; kappa*g*s >= 3N on this image.
    lam = F(1, 1 << 96)
    zeta = F(1, 6400)
    Cp = F(101, 100)*(1+zeta)*(1+lam)**2
    Ca = 4*F(101, 100)*(1+zeta)
    assert Cp/2 < F(51, 100)
    assert (Ca/2)**2 < 8*F(72, 100)**2
    assert (1+8*lam)**4 < F(1001, 1000)
    assert F(72, 100)*F(1001, 1000) < F(721, 1000)
    assert (1+F(1, 128*W))**3 < 2
    assert F(721, 1000)**64 < F(1, 8)
    assert Ca/2 < F(2021, 1000)
    assert F(2021, 4000)*F(1001, 1000) < F(721, 1000)
    assert F(2*4, 96) == F(1, 12)
    assert F(1, 12) + F(7, 8) == F(23, 24)
    # For N >= 1024, one bit of passive-reference error and log2(6) < 3
    # leave the threshold 3N/128 strictly between both estimated free energies.
    n = 1024
    assert 2 + F(n, 64) < F(3*n, 128) < F(3*n, 64) - 4 - F(n, 64)


def central_word_edits():
    rows = ((1, -2, 3), (-1, 3, 4), (1, 2, -4))
    degrees = [sum(abs(lit) == i for row in rows for lit in row) for i in range(1, 5)]
    words = list(product(BITS, repeat=len(degrees)))
    scores = {z: loss(z, rows) for z in words}
    for y, z in product(words, repeat=2):
        changes = sum(d for d, a, b in zip(degrees, y, z) if a != b)
        assert abs(scores[y]-scores[z]) <= changes
    return len(words)**2


if __name__ == '__main__':
    constants()
    old, direct, odds, cells = event_transfers()
    print(f"Verified {old} old raw words, {direct} independent spliced free-copy "
          f"event words, {odds} conditional-odds spans, {cells} exact accepted-law "
          "event cells, and the original-strength failure exponents.")
    print(f"Verified {central_word_edits()} occurrence-weighted center edits and the partition threshold.")
