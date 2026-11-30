"""Check the anonymous universal omission word and the one-profile signed constructor."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb, log
from random import Random

from networkx import Graph, connected_components

from anonymous_signed_banks_on_the_full_socket_print import (
    bank_edges, component_profiles, joined_profile_word, omission_chain, one_profile_printed,
    one_profile_word, packet_autarky,
)
from check_pivots_from_received_row_parities import faces
from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import literal_score, transformed
from choosing_pivot_polarities_before_exterior_pairs import forest_word, parity_error
from exact_exterior_sign_balance_on_the_complete_pivot_reduction import DEGREE, connect_and_complement
from exterior_pair_waves_before_pivot_repair import role_rows
from high_girth_tables_for_balanced_pivot_sources import ordinary_rows
from interpolating_a_basis_of_the_original_pivot_parities import insert, odd_target
from orienting_copied_pivots_without_the_partition import profiles as unsigned_profiles
from regular_socket_lifts_of_balanced_pivot_rows import SocketLift


def record(mode, complement):
    groups = (range(15), range(15, 30)) if mode < 2 else (range(0, 30, 2), range(1, 30, 2))
    values = []
    for side, bank in enumerate(groups):
        for j in bank:
            values.extend((2 * j + 1, (2 * j + 2) * (-1 if mode in (side, 2) else 1)))
    return tuple(-v if complement else v for v in values)


def informative_fixture():
    base = [record(m, c) for m, c in product(range(2), repeat=2) for _ in range(4)]
    base += [record(2, c) for c in range(2)]
    copies = 12
    lift = SocketLift(base, copies, 108, rng=Random(7501), by_sign=True)
    original = ordinary_rows(tuple(lift.materialize()))
    received, _ = transformed(original, Random(2863))
    grouped = role_rows(received)
    previous, colors, dimensions = unsigned_profiles(grouped)
    assert dimensions == (59, 60) and len(set(colors.values())) == 60
    assert sorted(Counter(g for g, _ in previous.values()).values()) == [24, 192]
    profiles = component_profiles(grouped)
    assert sorted(map(len, profiles.values())) == [2 * copies, 16 * copies]
    main = max(profiles.values(), key=len)
    common = []
    trials = 0
    for side in (0, 1):
        edges = bank_edges(main, (side,))
        # Independent brute force on the disjoint bipartite type pairs.
        graph = Graph()
        graph.add_edges_from((abs(a), abs(b)) for a, b in edges)
        price = 0
        for sites in connected_components(graph):
            block = [(a, b) for a, b in edges if abs(a) in sites]
            price += min(sum(values[abs(a)] == (a < 0) and values[abs(b)] == (b < 0)
                             for a, b in block)
                         for bits in product(range(2), repeat=len(sites))
                         for values in [dict(zip(sites, bits))])
            trials += 2**len(sites)
        common.append(price)
    assert min(common) * 32 > 3 * len(original)
    equations = {}
    assert not all(insert(equations, sum(1 << abs(v) for v in row), odd_target(row))
                   for row in original)
    scores = []
    for seed in range(8):
        raw, _ = transformed(original, Random(500 + seed))
        word, price = one_profile_word(raw)
        assert price == literal_score(raw, word) == 0
    for decorated in (False, True):
        _, _, blocks = print_native(original, decorated)
        native, _ = transformed([row for block in blocks for row in block], Random(534 + decorated))
        word, price = one_profile_printed(native)
        assert literal_score(native, word) == price == 0
        scores.append((len(native), price))
    return len(original), trials, common, scores


def complete_omissions():
    sites = [tuple(range(1 + 60 * j, 61 + 60 * j)) for j in range(3)]
    base = connect_and_complement(sites, 992, complete_connectors=True)
    lift = SocketLift(base, 1, 62, rng=Random(9051), by_sign=True)
    source = ordinary_rows(tuple(lift.materialize()))
    rows, names = transformed(source, Random(440))
    chain = omission_chain(rows)
    first = min(abs(p) for p, _, _ in source)
    want = [{abs(names[first + i]) for i in range(g * 1984, (g + 1) * 1984)} for g in range(3)]
    assert chain.replication == 1 and chain.directed and list(map(set, chain.primary_groups)) == want
    assert len(chain.connector_pivots) == 2 * 1922
    grouped = role_rows(rows)
    body = [r for group in chain.primary_groups for p in group for r in grouped[p]]
    connectors = [r for p in chain.connector_pivots for r in grouped[p]]
    body_names = {abs(v) for r in body for v in r}
    assert body_names.isdisjoint(chain.autarky)
    assert all(any(abs(v) in chain.autarky and chain.autarky[abs(v)] != (v < 0) for v in r)
               for r in connectors)
    all_names = {abs(v) for r in rows for v in r}
    costs = []
    rng = Random(264)
    for _ in range(6):
        word = {v: rng.randrange(2) for v in all_names} | chain.autarky
        assert literal_score(rows, word) == literal_score(body, word)
        costs.append(literal_score(connectors, word))
    word, price = joined_profile_word(rows, chain)
    assert literal_score(rows, word) == price == 0
    # An opposite signed swap on one private clone preserves every unsigned profile and all quotas.
    one = abs(names[next(iter(lift.clouds[183]))])
    assert one in chain.autarky and one not in body_names
    positive = next(i for i, row in enumerate(rows) if one in row)
    negative = next(i for i, row in enumerate(rows) if -one in row)
    broken = list(rows)
    for i in (positive, negative):
        broken[i] = tuple(-a if abs(a) == one else a for a in broken[i])
    try:
        omission_chain(broken)
    except ValueError as exc:
        assert "universal connector word" in str(exc)
    else:
        raise AssertionError("the contradictory private sign was accepted")
    return len(rows), len(connectors), tuple(map(len, chain.primary_groups)), len(chain.autarky), costs


def local_packets():
    # Two protected sites, one in each bank. All edits of both survive one partial word.
    rows = [(61 if j < 15 else -61, 2*j + 1, (-1 if j < 15 else 1)*(2*j + 2)) for j in range(30)]
    checked = 0
    for index in range(64):
        observed, mapping = transformed(rows, Random(4101 + index))
        pivot = abs(mapping[61])
        group = role_rows(observed, (pivot,))
        banks = [[r for r in group[pivot] if (r[0] < 0) == (sign ^ (mapping[61] < 0))]
                 for sign in (0, 1)]
        exposed = {abs(mapping[v]) for v in (1, 31)}
        partial = packet_autarky([(pivot, banks)], 0, exposed)
        assert exposed.isdisjoint(partial)
        for bits in product(range(2), repeat=2):
            assert literal_score(observed, partial | dict(zip(exposed, bits))) == 0
            checked += len(rows)
    # Three actual entirely fresh indices of the canonical omission shores.
    counts = Counter()
    for omitted in range(31):
        names = [v for v in range(31) if v != omitted]
        counts.update(zip(names[::2], names[1::2]))
    assert min(counts[e] for e in ((2, 3), (2, 4), (3, 4))) >= 1
    return checked, [counts[e] for e in ((2, 3), (2, 4), (3, 4))]


def folded_and_rate_controls():
    laws = faces()
    tested = 0
    for domain, variable in {key[:2] for key in laws}:
        combined = []
        for sign in (1, 2):
            edges = [(a+1, (b+1)*(-1)**phase) for (a, b), (phase, _) in laws[domain, variable, sign].items()]
            assert not parity_error(edges, forest_word(edges))
            combined.extend(edges)
            tested += len(edges)
        assert parity_error(combined, forest_word(combined)) > 0
    mean = sum(Fraction(min(a, b) * comb(15, a) * comb(15, b) * 3**(30-a-b), 4**30)
               for a, b in product(range(16), repeat=2))
    margin = mean - Fraction(45, 16)
    assert Fraction(46, 10000) < margin < Fraction(47, 10000)
    assert 1/(9*64*8) - 2*log(2)/DEGREE > .00021
    assert 2*(10/3-45/16-1/100)**2/(40/3)-60*log(2)/DEGREE > .039
    assert 62/24 - 5580*log(2)/DEGREE > 2.58
    return tested, float(mean), float(margin)


if __name__ == "__main__":
    print("Switched literal packet scores and fresh triangle multiplicities", local_packets())
    print("Folded signed edges, fair optimized price and strict gap", folded_and_rate_controls())
    print("Old rows, fixed-bank valuations and costs, full hidden prints", informative_fixture())
    print("Anonymous three-group source, connector rows, primary sizes, fixed bits and connector costs",
          complete_omissions())
