"""Original-site boundaries, exact private starts and heat baths on the printed collision model."""

from collections import Counter, defaultdict
from math import comb

from check_sat_loss_at_five_row_junctions import print_native
from parity_scores_at_five_row_junctions import COLD, thermal_table
from passive_packet_perfect_sample import coin
from winding_at_signed_five_row_junctions import complete_source_word


def one_site_boundary(clauses, errors):
    """On a linear source, count collisions after each base-site flip or a reference flip."""
    errors = set(errors)
    scopes = [tuple(map(abs, row)) for row in clauses]
    incident = defaultdict(list)
    occupied = Counter()
    for i, scope in enumerate(scopes):
        for site in scope:
            incident[site].append(i)
        if i in errors:
            occupied.update(scope)
    if any(d > 1 for d in occupied.values()):
        raise ValueError("the supplied error set must be a matching")
    neighbors = {}
    for site, changed in incident.items():
        increments = Counter()
        for i in changed:
            delta = -1 if i in errors else 1
            for v in scopes[i]:
                increments[v] += delta
        neighbors[site] = sum(comb(occupied[v]+delta, 2) for v, delta in increments.items())
    other_reference = sum(comb(len(rows)-occupied[v], 2) for v, rows in incident.items())
    return neighbors, other_reference


def completed_start(source, raw, decorated, rng, *, reference=0, minimum=True, t=COLD):
    """Draw the native private conditional after minimizing or thermalizing the source auxiliaries."""
    packed = source.extend_minimum(raw, reference)
    rows = tuple(source.rows())
    names = {abs(v) for row in rows for v in row}
    junctions = {v: (packed >> (v-1)) & 1 for v in names}
    if not minimum:
        h0, h1, h2, h3 = thermal_table(decorated, t)
        r = h0*h2**3/(h1**3*h3)
        wrong_prob = {}
        for j, ((a, b, c, d), parity, middle) in enumerate(source.channels()):
            left = junctions[a] ^ junctions[b]
            right = junctions[c] ^ junctions[d] ^ parity
            if left == right:
                repeats = source.pair_repetitions[j//3]
                if repeats not in wrong_prob:
                    residual = r**(2*repeats)
                    wrong_prob[repeats] = residual/(1+residual)
                junctions[middle] = left ^ coin(wrong_prob[repeats], rng)
            else:
                junctions[middle] = rng.randrange(2)
        junctions[source.variables-1] = rng.randrange(2)
        junctions[source.variables] = rng.randrange(2)
    return complete_source_word(rows, decorated, t, junctions, rng)


def swap_equal_matching_fibers(source, left, right, word, decorated, rng, t=COLD):
    """Swap two supplied equal-histogram legal base atoms, with an exact private refresh."""
    names = sorted({abs(v) for row in source.base for v in row})
    current = sum(word[v] << (v-1) for v in names)
    if word[source.reference] or current not in (left, right):
        return word
    profiles = []
    for raw in (left, right):
        used = set()
        counts = Counter()
        for row in source.base:
            truth = sum(((raw >> (abs(v)-1)) & 1) ^ (v < 0) for v in row)
            counts[truth] += 1
            if truth % 2 == 0:
                scope = set(map(abs, row))
                if used.intersection(scope):
                    raise ValueError("both supplied atoms must have matching errors")
                used.update(scope)
        profiles.append(counts)
    if profiles[0] != profiles[1]:
        raise ValueError("the supplied base atoms must have equal literal histograms")
    other = right if current == left else left
    return completed_start(source, other, decorated, rng, t=t, minimum=False)


def native_clock_rows(source, decorated):
    """Collect the actual printed clauses that can change under each named physical clock."""
    _, _, blocks = print_native(tuple(source.rows()), decorated)
    incidence = defaultdict(list)
    for block in blocks:
        for row in block:
            for v in row:
                incidence[abs(v)].append(row)
    return incidence


def clock_probability(incidence, word, site, t=COLD):
    """Probability of setting one microscopic bit to one in its physical heat bath."""
    fails = [0, 0]
    for row in incidence[site]:
        if any(word[abs(v)] ^ (v < 0) for v in row if abs(v) != site):
            continue
        fails[int(-site in row)] += 1
    return t**fails[1]/(t**fails[0]+t**fails[1])
