"""Check typed two-copy words alongside exact optimum preservation and graph coloring."""

from collections import Counter, defaultdict
from itertools import combinations, product
from random import Random

from check_odd_right_labels_on_the_zero_noise_folded_sat_test import contradictory_source
from check_sat_loss_at_five_row_junctions import print_native
from check_three_right_labels_on_two_copies_of_an_unsatisfiable_formula import EVEN, GUARD, NONZERO, ZERO
from check_unconditioned_three_occurrence_native_sources import literal_score, transformed
from decoding_old_witnesses_from_short_odd_outer_lists import clauses_by_component
from gaussian_witnesses_on_signed_ordinary_triples import lift_named_word
from odd_right_labels_for_conditioned_folded_sat_queries import folded_right_bit, project
from public_two_copy_lists_for_gap_sat import (
    LAST, MIDDLE, chain_rows, from_graph, from_sat, lift_sat, map_with_kernel,
    public_types_from_regular_print, recover_sat,
)


def chains():
    endpoint_cases = helper_cases = 0
    for length in (6, 9):
        literals = tuple(range(1, 1+length))
        helpers = tuple(range(length+1, 2*length-2))
        rows = [row for row, _ in chain_rows(literals, helpers)]
        for endpoints in product((0,1), repeat=length):
            word = dict(zip(literals, endpoints))
            costs = [literal_score(rows, {**word, **dict(zip(helpers, h))})
                     for h in product((0,1), repeat=len(helpers))]
            assert min(costs) == int(not any(endpoints))
            endpoint_cases += 1
            helper_cases += len(costs)
    rounds = 0
    for d in range(1, 6):
        for statuses in product((0, 1, None), repeat=d):
            bad = statuses.count(None)
            good = [x for x in statuses if x is not None]
            errors = min(good.count(0), good.count(1)) + bad
            paid = sum(x != y for x, y in combinations(good, 2)) + bad
            assert errors <= paid
            rounds += 1
    return endpoint_cases, helper_cases, rounds


def graphs():
    for a in range(1, 16):
        img = map_with_kernel(a)
        assert sorted(img).count(0) == 2 and img[a] == 0
        assert all(img[x ^ y] == img[x] ^ img[y] for x, y in product(range(16), repeat=2))
    results = []
    for missing in (True, False):
        edges = [e for e in combinations(range(16), 2) if not (missing and e == (0, 15))]
        encoded = from_graph(16, edges)
        colors = list(range(1, 16)) + [1]
        raw = encoded.lift_colors(colors)
        assert encoded.read_cells(raw) == colors
        cost = literal_score(encoded.rows, raw)
        assert cost == sum(colors[u] == colors[v] for u, v in edges) == int(not missing)
        assert set(Counter(abs(v) for r in encoded.rows for v in r).values()) == {5}
        results.append((len(edges), len(encoded.rows), cost))
    return results


def sat():
    rng = Random(35826)
    exceptions = []
    for source in ([(-1,2,3), (1,2,3), (-1,-2,3), (1,-2,-3), (1,2,-3)], contradictory_source()):
        source, _ = transformed(source, rng)
        names = sorted(set(abs(v) for row in source for v in row))
        raw_scores = [(literal_score(source, w), w)
                      for b in product((0, 1), repeat=len(names)) for w in [dict(zip(names,b))]]
        optimum = min(v for v, _ in raw_scores)
        encoded = from_sat(source)
        assert len(encoded.rows) == 4900*len(source)
        assert len(list(clauses_by_component(encoded.rows))) == 1
        assert set(Counter(abs(v) for row in encoded.rows for v in row).values()) == {5}
        assert public_types_from_regular_print(encoded.rows) == encoded.types
        important = [next(w for v,w in raw_scores if v == optimum),
                     max(raw_scores, key=lambda x:x[0])[1]]
        for w in important:
            full = lift_sat(encoded, source, w)
            assert literal_score(encoded.rows, full) == literal_score(source, w)
            assert recover_sat(encoded, source, full) == w
        tested = 0
        for _ in range(12):
            per_occurrence = [rng.choice((1, 2)) for j in range(encoded.cells)]
            full = encoded.lift_colors(per_occurrence)
            for visits in (0, 5, 20):
                for z in rng.sample(range(1, 6*len(encoded.base)+1), visits):
                    full[z] ^= 1
                w = recover_sat(encoded, source, full)
                assert literal_score(source, w) <= literal_score(encoded.rows, full)
                tested += 1
        broken = list(encoded.rows)
        broken[-1] = broken[0]
        try:
            public_types_from_regular_print(broken)
        except ValueError:
            pass
        else:
            raise AssertionError("an invalid connector pattern was accepted")
        exceptions.append((len(source), len(encoded.rows), optimum, len(raw_scores), tested, encoded))
    return exceptions


def noisy_output(encoded, key):
    rng = Random(key)
    types = public_types_from_regular_print(encoded.rows)
    chosen = defaultdict(list)
    for i, (names, allowance) in enumerate(types):
        if len(chosen[allowance]) < 7 and (rng.randrange(4) == 0 or not chosen[allowance]):
            chosen[allowance].append(i)
    pairs = [(rng.choice(chosen[a]), rng.choice(chosen[b]))
             for a, b in product((NONZERO, EVEN, GUARD, LAST, MIDDLE, ZERO), repeat=2)]
    names = {}
    values = {}
    left = {}
    stars = []
    for row_ids in pairs:
        row_tuple = tuple(encoded.rows[i] for i in row_ids)
        scopes = tuple(tuple(map(abs, row)) for row in row_tuple)
        labels = encoded.list_on(row_ids)
        domain = sum(1 << z for z in range(64) if all(
            any((z >> (3*j+i)) & 1 == (v > 0) for i, v in enumerate(row))
            for j, row in enumerate(row_tuple)))
        assert domain.bit_count() == 49 and all((domain >> z) & 1 for z in labels)
        for coords in ((0, 1), (2, 0)):
            U = tuple(scope[i] for scope, i in zip(scopes, coords))
            pi = [project(z, coords) for z in range(64)]
            f0 = rng.choice((1, 2, 3, 5, 6, 7))
            pbit = sum((f0 >> pi[z]) & 1 for z in labels) % 2
            assert left.setdefault((U,f0), pbit) == pbit
            star = []
            used = set()
            for sign, f in ((1, f0), (-1, 15 ^ f0)):
                enabled = domain & sum(1 << z for z in range(64) if (f >> pi[z]) & 1)
                for _ in range(15):
                    while True:
                        g = rng.getrandbits(64) & domain
                        h = g ^ (domain ^ enabled) ^ (enabled & rng.getrandbits(64)
                                                      & rng.getrandbits(64) & rng.getrandbits(64))
                        addresses = tuple(min(z, domain ^ z) for z in (g, h))
                        if addresses[0] != addresses[1] and used.isdisjoint(addresses):
                            break
                    used.update(addresses)
                    signed = []
                    for v, address in zip((g,h), addresses):
                        name = names.setdefault((scopes,address), len(names)+1)
                        val = folded_right_bit(labels, domain, address)
                        assert values.setdefault(name, val) == val
                        signed.append(name if v == address else -name)
                    star.append((sign,*signed))
            stars.append((pbit,star))
    rows = []
    for i, (bit, star) in enumerate(stars):
        for partner in (0, 1):
            p = len(names)+2*i+partner+1
            values[p] = bit
            k = (-1)**partner
            rows.extend((s*p,k*a,k*b) for s,a,b in star)
    cost = literal_score(rows, values)
    assert cost*32 < 3*len(rows)
    hidden = []
    for decorated in (False, True):
        _, _, blocks = print_native(rows, decorated)
        physical = lift_named_word(rows, values, decorated)
        received, rename = transformed([r for b in blocks for r in b], rng)
        named = {abs(v):physical[u] ^ (v < 0) for u,v in rename.items()}
        assert literal_score(received, named) == cost
        hidden.append(len(received))
    return len(stars), len(rows), cost, hidden


if __name__ == "__main__":
    print("All endpoint and helper choices, all majority-and-charge configurations", chains())
    print("Critical graph and deleted edge, printed clause count and exact attained loss", graphs())
    controls = sat()
    print("Old and new sizes, exact optimum, original truth words and perturbed raw decodes",
          [record[:-1] for record in controls])
    print("Question-dependent two-copy exterior on SAT and UNSAT, both named printers",
          [noisy_output(record[-1], 4819+i) for i, record in enumerate(controls)])
