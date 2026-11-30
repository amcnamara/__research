"""Test whole-token erasure, signed index links, and the native words they support."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import permutations, product
from random import Random

from charged_quartet_cuts_on_expanding_sat_sources import closest_scope_choices, majority_word, transversal_triples
from check_reconstructed_left_questions_and_original_clauses import faces
from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import literal_score
from high_girth_tables_for_balanced_pivot_sources import ordinary_rows
from identifying_left_queries_from_opposite_folded_banks import bank_scopes, selector_relations
from numbering_and_sibling_pairs_on_both_native_sat_printers import record_from_native
from reading_folded_sat_domains_after_support_erasing_trims import (
    match_signed_links, retained_numbered_word, retained_relations,
)
from recovering_original_clauses_from_repeated_query_evaluations import colored_scope_edges, recover_original
from removing_copy_indices_from_complete_signed_stars import projected_signature, remove_indices
from replaying_cut_orientations_on_the_numbered_folded_quotient import complete_literal_word


def context_control(correlated):
    # Each endpoint has an unsigned twin. Shared latent biases can separate their full links.
    rng = Random(4417)
    raw = range(1, 5)
    k = 5
    names = list(range(1, k * len(raw) + 1))
    rng.shuffle(names)
    hidden = {key: v if rng.randrange(2) else -v
              for key, v in zip(product(raw, range(k)), names, strict=True)}
    weights, true = Counter(), Counter()
    for latent in (1, 2):
        for a, b, c, d in product((1, 2), (3, 4), (1, 2), (3, 4)):
            w = (1 + 2 * (a == latent) * correlated) * (1 + 2 * (c == latent) * correlated)
            w *= b - 2
            star = (((a, -b),), ((c, -d),))
            for js in permutations(range(k), 4):
                phi = dict(zip((1, 2, 3, 4), (hidden[abs(v), j] * (1 if v > 0 else -1)
                                               for v, j in zip((a, -b, c, -d), js, strict=True)), strict=True))
                printed = projected_signature((((1, 2),), ((3, 4),)), phi)
                weights[printed] += w
                true[star] += w
    try:
        remove_indices(weights, omit_connectors=False)
    except ValueError as error:
        assert "repeated open neighborhoods" in str(error)
    else:
        raise AssertionError("unsigned neighborhoods unexpectedly separated the twins")
    result = remove_indices(weights, omit_connectors=False, match_names=match_signed_links)
    ref = next(j for j in range(k) if result.index[abs(hidden[1, j])] == 0)
    image = {x: result.signed_name[abs(hidden[x, ref])] * (1 if hidden[x, ref] > 0 else -1)
             for x in raw}
    expected = Counter()
    for star, w in true.items():
        expected[projected_signature(star, image)] += w
    assert result.weights == expected
    if correlated:
        for (x, _), v in hidden.items():
            assert result.signed_name[abs(v)] * (1 if v > 0 else -1) == image[x]
    return len(weights), len(expected)


def numerical_charge():
    checked = 0
    for noise in (F(1, 8), F(1, 128), F(1, 2**25), F(1, 2**51)):
        for k in range(1, 63):
            error = (1 - (2 * noise - 1)**k) / 2
            assert error >= noise
            checked += 1
        assert (1-noise) * noise**3 == noise**3 - noise**4
        for forced in (9, 12, 16):
            optional = 49 - forced
            assert optional * (1-noise) * noise**(optional-1) < noise**forced - noise**optional
            checked += 1
    delta = F(1, 2**25)
    for u in range(1, 21):
        rho = delta**2 / (16 * 35**u)
        # The ratio 35*delta^(2*3^u) decreases; the worst collision term is u=1.
        scaled = 35 * delta**3 + 35**u * 2*rho/(1-rho)
        assert scaled < delta**2 / 2
        checked += 1
    return checked


def fourier_controls():
    """Direct cube energies versus squared Walsh coefficients for asymmetric folded words."""
    rng = Random(6082)
    tested = 0
    width = 5
    full = 2**width-1
    for noise in (F(1, 8), F(1, 3)):
        for _ in range(6):
            half = [rng.choice((-1, 1)) for _ in range(2**(width-1))]
            values = half + [-v for v in reversed(half)]
            coefficients = [F(sum(value * (-1)**((s & x).bit_count() % 2)
                                   for x, value in enumerate(values)), full+1) for s in range(full+1)]
            assert all(not value for s, value in enumerate(coefficients) if not s.bit_count()%2)
            for optional in range(1, full):
                total = F()
                shift = optional
                while True:
                    mass = (1-noise)**shift.bit_count() * noise**(optional.bit_count()-shift.bit_count())
                    total += mass * F(sum(values[x] != values[x ^ shift] for x in range(full+1)), full+1)
                    if not shift:
                        break
                    shift = (shift-1) & optional
                spectral = sum(value**2 * (1 - (2*noise-1)**(s & optional).bit_count()) / 2
                               for s, value in enumerate(coefficients))
                assert total == spectral >= noise * sum(v*v for s, v in enumerate(coefficients) if s & optional)
                tested += 1
    return tested


def erased_one_round(reversed_rows=()):
    """Full unsigned and signed supports at every variable of a hidden five-occurrence source."""
    rng = Random(16619)
    old = transversal_triples()
    planted = {v: rng.randrange(2) for row in old for v in row}
    left_gauge = {v: rng.randrange(2) for v in planted}
    holes = [sum((1-planted[v]) << j for j, v in enumerate(scope)) ^ (7 if i in reversed_rows else 0)
             for i, scope in enumerate(old)]
    incident = defaultdict(list)
    for i, scope in enumerate(old):
        for j, v in enumerate(scope):
            incident[v].append((i, (holes[i] >> j) & 1))
    erase_at = set()
    for v, cells in incident.items():
        side, k = Counter(b for _, b in cells).most_common(1)[0]
        agree = [i for i, b in cells if b == side]
        # Each selected scope costs one complete local surplus. The opposite signing rebates it.
        erase_at.update((v, i) for i in agree[:2*k-5])
    measures = faces()
    arms = defaultdict(lambda: [set(), set()])
    removed = set()
    signed_sites = list(range(1, 64 * len(old) + 1))
    rng.shuffle(signed_sites)
    signed_sites = [v if rng.randrange(2) else -v for v in signed_sites]
    for i, scope in enumerate(old):
        hole = holes[i]
        center = hole ^ 7
        domain = 255 ^ (1 << hole)
        names = sorted({a for arm in measures[hole][0] for edge in arm for a in edge[:2]})
        mapping = dict(zip(names, signed_sites[64*i:64*(i+1)], strict=True))
        for j, v in enumerate(scope):
            for side, edges in enumerate(measures[hole][j]):
                for a, b, h in edges:
                    x, y = mapping[a], mapping[b]
                    translated = (*sorted((abs(x), abs(y))), h ^ (x < 0) ^ (y < 0))
                    difference = (a-1) ^ (b-1) ^ (domain if h else 0)
                    if ((v, i) in erase_at and side == ((hole >> j) & 1)
                            and difference == domain ^ (1 << center)):
                        removed.add((v, translated))
                    else:
                        arms[v][side ^ left_gauge[v]].add(translated)
    assert len(removed) == len(erase_at) * 32
    supports = [tuple(map(frozenset, banks)) for banks in arms.values()]
    _, local = bank_scopes(supports)
    marked = [set(colors.values()) for _, _, colors in colored_scope_edges(local)]
    assert Counter(map(len, marked)) == Counter(6 if any((v, i) in erase_at for v in scope) else 7
                                                for i, scope in enumerate(old))
    relations, union = retained_relations(supports)
    assert all(len(labels) == 7 for labels in union)
    recovered = recover_original(relations, union)
    subject = majority_word(recovered.clauses)
    assert len(recovered.clauses) == len(old) and literal_score(recovered.clauses, subject) == len(reversed_rows)
    chosen = closest_scope_choices(recovered, relations, subject)
    exterior = {}
    for label, (_, words) in zip(chosen, relations, strict=True):
        exterior.update(words[label])
    return supports, exterior, len(removed)


def diagnostic_anchors():
    """Isolate each signed two-copy predicate with four proper nonsingleton records."""
    scopes = transversal_triples()
    incident = defaultdict(list)
    for i, scope in enumerate(scopes):
        for v in scope:
            incident[v].append(i)
    rng = Random(6112)
    holes = [rng.randrange(8) for _ in scopes]
    checked = 0
    for v, w in product(incident, repeat=2):
        hosts = list(zip(incident[v][:2], incident[w][:2], strict=True))
        assert set(scopes[hosts[0][0]]) & set(scopes[hosts[1][0]]) == {v}
        assert set(scopes[hosts[0][1]]) & set(scopes[hosts[1][1]]) == {w}
        tables = []
        for i, j in hosts:
            domains = [(a, b) for a, b in product(range(8), repeat=2) if a != holes[i] and b != holes[j]]
            t, s = scopes[i].index(v), scopes[j].index(w)
            fibers = [sum(1 << z for z, (a, b) in enumerate(domains)
                          if ((a >> t) & 1) + 2*((b >> s) & 1) == h) for h in range(4)]
            tables.append({f: sum(fibers[h] for h in range(4) if f >> h & 1) for f in range(1, 15)})
        full = 2**49 - 1
        for true in range(1, 15):
            allowed = set(range(1, 15))
            for table in tables:
                forced = table[true]
                optional = full ^ forced
                observed = forced | (optional & -optional)
                opposite = optional | (forced & -forced)
                assert max(observed.bit_count(), opposite.bit_count()) < 48
                allowed &= {f for f, bits in table.items() if not bits & ~observed
                            and not (full ^ bits) & ~opposite}
            assert allowed == {true}
            checked += 1
    return checked


def erased_two_rounds():
    """Two- and three-entry moves enforce every genuine evaluation without singleton marks."""
    labels = list(product(range(1, 8), repeat=2))
    full = (1 << len(labels)) - 1
    raw = []
    for j, k in product(range(3), repeat=2):
        for f in range(2, 16, 2):
            values = [(f >> (((a >> j) & 1) + 2*((b >> k) & 1))) & 1 for a, b in labels]
            arms = [set(), set()]
            for side in (0, 1):
                optional = [z for z, v in enumerate(values) if v != side]
                for z in optional:
                    i, l = [v for v in optional if v != z][:2]
                    start = (1 << z) - 1
                    middle = start ^ (1 << i) ^ (1 << l)
                    end = start ^ (1 << z)
                    for a, b in ((start, middle), (middle, end)):
                        a, b = a, full ^ b
                        assert ((a ^ b) ^ full).bit_count() in (2, 3)
                        assert all((a ^ b) >> t & 1 for t, v in enumerate(values) if v == side)
                        a0, b0 = min(a, a ^ full), min(b, b ^ full)
                        arms[side].add((*sorted((a0, b0)), int((a != a0) ^ (b != b0))))
            raw.append(arms)
    names = sorted({v for arms in raw for arm in arms for a, b, _ in arm for v in (a, b)})
    rng = Random(18482)
    ids = list(range(1, len(names)+1))
    rng.shuffle(ids)
    phi = {v: i if rng.randrange(2) else -i for v, i in zip(names, ids, strict=True)}
    supports = []
    for arms in raw:
        shown = [frozenset((*sorted((abs(phi[a]), abs(phi[b]))), h ^ (phi[a] < 0) ^ (phi[b] < 0))
                           for a, b, h in arm) for arm in arms]
        if rng.randrange(2):
            shown.reverse()
        supports.append(tuple(shown))
    _, local = bank_scopes(supports)
    assert len(local) == 1 and not next(colored_scope_edges(local))[2]
    banks, relations = selector_relations(supports, width_cap=len(supports))
    assert len(relations) == 1
    _, words = relations[0]
    assert len(words) == len(labels) == 49
    # On two seven-point cubes only dictators split the 49 labels as 21 and 28.
    axes = {i: int(sum(w[i] for w in words) == 28) for i in range(len(banks))
            if sum(w[i] for w in words) in (21, 28)}
    assert len(axes) == 6
    center, = [w for w in words if all(w[i] == value for i, value in axes.items())]
    return supports, words[center], (len(banks), len(names), sum(len(b) for a in raw for b in a))


def supported_native(supports, exterior, frames_per_query=6, perfect=True, expect_blind_zero=True, extra_reader=None,
                     *, baseline_reader=retained_numbered_word):
    """Emit retained records with sixty distinct injection positions and score the learned word."""
    rng = Random(92011)
    frames = []
    for arms in supports:
        for _ in range(frames_per_query):
            signed = []
            indices = rng.sample(range(67), 60)
            for arm in arms:
                ordered = sorted(arm)
                for _ in range(15):
                    a, b, h = rng.choice(ordered)
                    phase = rng.randrange(2)
                    signed.extend(((a, phase), (b, phase ^ h)))
            frames.append([((v, j), s) for (v, s), j in zip(signed, indices, strict=True)])
    keys = sorted({key for frame in frames for key, _ in frame})
    names = list(range(1, len(keys)+1))
    rng.shuffle(names)
    physical = {k: v if rng.randrange(2) else -v for k, v in zip(keys, names, strict=True)}
    lifted = tuple((i, tuple(physical[key] * (-1)**s for key, s in frame))
                   for i, frame in enumerate(frames) for _ in range(2))
    rows = ordinary_rows(lifted)
    bits = {abs(v): exterior[key[0]] ^ (v < 0) for key, v in physical.items()}
    scores = []
    for decorated in (False, True):
        _, _, blocks = print_native(rows, decorated)
        printed = [clause for block in blocks for clause in block]
        rng.shuffle(printed)
        recovered, mode = record_from_native(printed)
        assert recovered.rows == tuple(rows) and mode == decorated
        stars = {s.pivot: recovered.rows[30*i:30*i+30] for i, s in enumerate(recovered.stars)}
        identity = {abs(v): abs(v) for row in printed for v in row}
        result = []
        for proposed in (bits, {v: 1-b for v, b in bits.items()}, dict.fromkeys(bits, 0)):
            word, value = complete_literal_word(printed, recovered.rows, mode, identity, stars, proposed)
            assert value == literal_score(printed, word)
            result.append(value)
        assert max(result[:2]) * 16 < 45 * len(stars)
        if perfect:
            assert result[:2] == [0, 0]
        blind, blind_cost = baseline_reader(printed)
        assert blind_cost == literal_score(printed, blind)
        if expect_blind_zero:
            assert blind_cost == 0
        row = (len(printed), tuple(result), blind_cost)
        if extra_reader is not None:
            extra_word, extra_cost = extra_reader(printed)
            assert extra_cost == literal_score(printed, extra_word) == 0
            row += (extra_cost,)
        scores.append(row)
    return scores


def main():
    print("Signed context matches with and without genuine twins", [context_control(b) for b in (False, True)])
    print("Exact trim and gap prices", numerical_charge(), "literal Fourier energies", fourier_controls())
    print("Two-scope, two-per-bank signed anchors", diagnostic_anchors())
    supports, exterior, removed = erased_one_round()
    print("Erased signed bank-token incidences", removed, "six visible markers per seven labels",
          "recovered right word sites", len(exterior), flush=True)
    print("Complete post-trim native sample scores", supported_native(supports, exterior), flush=True)
    supports, exterior, removed = erased_one_round((0, 6))
    print("Two reversed old signs, legal erased incidences", removed,
          "native scores", supported_native(supports, exterior, perfect=False), flush=True)
    supports, exterior, counts = erased_two_rounds()
    print("Two-round queries, masks and retained signed edges", counts, "all 49 labels without marks",
          supported_native(supports, exterior, frames_per_query=1), flush=True)


if __name__ == "__main__":
    main()
