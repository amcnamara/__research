"""Test the true two-bank tilt, every-subset incidence price and complete signed SAT words."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from pathlib import Path
from random import Random
from tempfile import TemporaryDirectory

import networkx as nx

from check_fair_radius_one_rules_on_registered_sat_stars import scaled_socket
from check_growing_exterior_balls_on_registered_sat_stars import incumbent_word, literal_scores
from check_packed_numbered_words_on_physical_sat_conflicts import write_native
from exact_exterior_sign_balance_on_the_complete_pivot_reduction import (
    COST_TILT, COUNT_TILT, DEGREE, PRE_JOIN_FRACTION, REPAIR, balanced_fallback,
    conditioned_rate, log_bounds,
)
from one_shore_majorities_on_numbered_sat_stars import priced_banks
from packed_numbered_words_on_physical_sat_conflicts import PackedNative
from regular_socket_lifts_of_balanced_pivot_rows import parameters_at_rate


def physical_histogram(arm):
    """Number each pair's four literal truth patterns separately, tracking total false sites."""
    bank = Counter({(0, 0): 1})
    for _ in range(arm):
        extended = Counter()
        for (critical, false), count in bank.items():
            for a, b in product((0, 1), repeat=2):
                extended[critical+a*b, false+a+b] += count
        bank = extended
    joint = Counter()
    for (a, i), x in bank.items():
        for (b, j), y in bank.items():
            joint[min(a, b), i+j] += x*y
    assert sum(joint.values()) == 2**(4*arm)
    return joint


def prices():
    for arm in range(1, 4):
        literal = Counter()
        for bits in product((0, 1), repeat=4*arm):
            hits = [bits[j]*bits[j+1] for j in range(0, len(bits), 2)]
            literal[min(sum(hits[:arm]), sum(hits[arm:])), sum(bits)] += 1
        assert literal == physical_histogram(arm)
    target, z, u = F(45, 16), COST_TILT, COUNT_TILT
    multiplicity = physical_histogram(15)
    tilted = {(f, k): F(n, 2**60)*z**f*u**(k-30)
              for (f, k), n in multiplicity.items()}
    normalizer = sum(tilted.values())
    log_m, log_M = log_bounds(normalizer)
    log_z, log_Z = log_bounds(z)
    log_2, log_Two = log_bounds(F(2))
    low_rate = target*log_z-log_M-60*log_Two/DEGREE
    high_rate = target*log_Z-log_m-60*log_2/DEGREE
    gap_low, gap_high = low_rate/(-log_z), high_rate/(-log_Z)
    assert F(1023286290, 10**18) < gap_low <= gap_high < F(1023286291, 10**18)
    assert F(5157509085, 10**21) < low_rate <= high_rate < F(5157509086, 10**21)
    assert low_rate > F(44, 10**8)*60*log_Two/DEGREE
    assert low_rate > 60*F(1, 4_000_000)**2

    # At the next lower even degree construct an exactly fair, strict-passing local type.
    # The three changes are uniform within their literal classes.
    law = {atom: mass/normalizer for atom, mass in tilted.items()}
    desired = target-F(1, 10**20)
    change_high = (desired-sum(f*prob for (f, k), prob in law.items()))/15
    delta_false = 30-sum(k*prob for (f, k), prob in law.items())
    change_low = change_high-delta_false/30
    changes = {(15, 60): change_high, (0, 0): change_low, (0, 30): -change_low-change_high}
    chi_squared = sum(d*d/law[atom] for atom, d in changes.items())
    repaired = dict(law)
    for atom, delta in changes.items():
        repaired[atom] += delta
    assert min(repaired.values()) > 0 and sum(repaired.values()) == 1
    assert sum(f*t for (f, k), t in repaired.items()) == desired
    assert sum(k*t for (f, k), t in repaired.items()) == 30
    # Every signed slot is in one transitive orbit, so the corrected marginals are fair.
    excess_kl = chi_squared + desired*log_Z-log_m-60*log_2/(DEGREE-2)
    assert excess_kl < -F(1364, 10**15)
    print("Independent literal histogram", len(law), "types; certified margin", float(gap_low),
          float(gap_high), "D-2 countertype strict loss deficit", float(target-desired),
          "KL slack at least", float(-excess_kl))
    rate = conditioned_rate(DEGREE, PRE_JOIN_FRACTION)[0]
    radii = []
    for exponent in (1, 30, 300, 800, 1600):
        n = 1 << exponent
        copies, g, _ = parameters_at_rate(n, DEGREE, REPAIR, rate, True, 60*n)
        radius = (g-2)//2
        assert g == 8 or DEGREE**(16*(radius+1)) <= copies
        radii.append((g, radius))
    print("Certified incidence length and full radius", radii)


def subset_expansion():
    count = 0
    for n in range(2, 6):
        possible = list(combinations(range(n), 2))
        for mask in range(1, 1 << len(possible)):
            edges = [edge for j, edge in enumerate(possible) if mask >> j & 1]
            g = nx.Graph(edges)
            forest_or_unicyclic = all(g.subgraph(c).number_of_edges() <= len(c)
                                      for c in nx.connected_components(g))
            predicted = all(len(set().union(*group)) >= len(group)
                            for size in range(1, len(edges)+1)
                            for group in combinations(edges, size))
            assert predicted == forest_or_unicyclic
            count += 1
    bad = [(0, 1)]*3 + [(2, 3)]
    assert len(set().union(*bad)) == len(bad)
    assert len(set().union(*bad[:3])) < 3
    print("Every-subset degree-two hyperedge expansion", count,
          "simple hosts and the four-site hidden excess")


def received_model(rows):
    """Choose a pivot matching from the signed rows; its two-star coins share an exterior root."""
    incidences = defaultdict(list)
    stars = defaultdict(list)
    for p, a, b in rows:
        stars[abs(p)].append((p, a, b))
        for lit in (a, b):
            sign = 1 if (p < 0) == (lit < 0) else -1
            incidences[abs(lit)].append((abs(p), sign))
    graph = nx.Graph()
    for site, ends in sorted(incidences.items()):
        assert len(ends) == 2 and ends[0][0] != ends[1][0]
        p, q = sorted(v for v, sign in ends)
        assert not graph.has_edge(p, q)
        graph.add_edge(p, q, site=site)
    parts = nx.bipartite.color(graph)
    first = sorted(p for p in graph if parts[p] == parts[min(graph)])
    # All 60-by-60 edges are present. A sorted matching makes both printer controls identical.
    other = sorted(set(graph)-set(first))
    assert len(first) == len(other) == 60 and graph.number_of_edges() == 60**2
    source = {}
    for p, q in zip(first, other):
        root = graph[p][q]['site']
        source[p] = source[q] = root
        influence = {e['site'] for v in (p, q) for _, _, e in graph.edges(v, data=True)}
        subgraph = nx.Graph((a[0], b[0]) for s, (a, b) in incidences.items() if s in influence)
        assert len(influence) == 119 and nx.is_tree(subgraph) and len(subgraph) == 120
    return stars, incidences, source


def conditional_rate(site, negative, incidences, source, root, value):
    chance = F(0)
    for p, sign in incidences[site]:
        if source[p] == root:
            # A positive literal is false at spin -1, a negative one at spin +1.
            chance += int((sign*value > 0) == negative)
        else:
            chance += F(1, 2)
    return chance/2


def controlled_mean(stars, incidences, source):
    total = F(0)
    for p, star in stars.items():
        root = source[p]
        seen = set()
        for _, a, b in star:
            for site in (abs(a), abs(b)):
                foreign = {source[q] for q, sign in incidences[site]}-{root}
                assert seen.isdisjoint(foreign)
                seen.update(foreign)
        conditional = []
        for val in (-1, 1):
            banks = [[], []]
            for pv, a, b in star:
                rates = [conditional_rate(abs(v), v < 0, incidences, source, root, val)
                         for v in (a, b)]
                banks[pv < 0].append(rates[0]*rates[1])
            conditional.append(banks)
            total += priced_banks(banks)/2
        ordinary = [j for j, row in enumerate(conditional[0][0])
                    if {row, conditional[1][0][j]} == {F(1, 16), F(9, 16)}]
        j, k = ordinary[:2]
        joint = sum(c[0][j]*c[0][k] for c in conditional)/2
        assert joint == F(41, 256) and joint != F(5, 16)**2
    return total


def sampled_exterior(incidences, source, rng):
    values = {root: rng.choice((-1, 1)) for root in sorted(set(source.values()))}
    bits = {}
    for site, ends in sorted(incidences.items()):
        p, sign = rng.choice(sorted(ends))
        bits[site] = int(sign*values[source[p]] > 0)
    return bits


def native_files(folder):
    for tag, rows in (('socket', scaled_socket()), ('fallback', tuple(balanced_fallback(30)))):
        previous = None
        for decorated in (False, True):
            path = folder/f'{tag}-{int(decorated)}.rows'
            digest = write_native(path, rows, decorated)
            wire = PackedNative(path)
            if tag == 'socket':
                stars, incidences, source = received_model(wire.raw.rows)
                mean = controlled_mean(stars, incidences, source)
                rng = Random(4071)
                costs = [literal_scores(wire, sampled_exterior(incidences, source, rng))
                         for _ in range(4)]
                old = literal_scores(wire, incumbent_word(wire.raw.rows))
                assert old == (0, 0)
                # Two unmatched, nonincident exterior names can now see a common pivot-pair seed.
                p = min(stars)
                q = next(q for q in stars if q != p and source[q] == source[p])
                def marks(v):
                    return [(s, {k for k, sign in ends}) for s, ends in incidences.items()
                            if any(k == v for k, sign in ends) and s != source[v]]
                a, b = next((one, two) for one in marks(p) for two in marks(q)
                            if one[1].isdisjoint(two[1])
                            and {source[i] for i in one[1]} & {source[i] for i in two[1]} == {source[p]})
                witnesses = [incidences[a[0]], incidences[b[0]]]
                roots = sorted({source[k] for ends in witnesses for k, sign in ends})
                covariance = F(0)
                for signs in product((-1, 1), repeat=len(roots)):
                    tape = dict(zip(roots, signs))
                    for (k, left), (j, right) in product(*witnesses):
                        covariance += F(left*right*tape[source[k]]*tape[source[j]], 4*2**len(roots))
                assert abs(covariance) == F(1, 4)
            else:
                graph = nx.Graph((abs(a), abs(b)) for _, a, b in wire.raw.rows)
                shores = nx.bipartite.color(graph)
                sites = [next(v for v in graph if shores[v] == j) for j in (0, 1)]
                costs = [literal_scores(wire, {v: bits[shores[v]] for v in graph})
                         for bits in product((0, 1), repeat=2)]
                assert len(graph) == 60 and sites[0] != sites[1] and costs == [(0, 0)]*4
                # Each pivot observes both shore bits. Its deficit is exactly 58 bits.
                assert 30*58 > len(graph)
                mean, old = F(0), (0, 0)
            record = (mean, costs, old)
            assert previous is None or previous == record
            previous = record
            print(path.name, len(wire.rows), digest, "true expected minimum", float(mean),
                  "actual pairs", costs, "prior", old, flush=True)


if __name__ == '__main__':
    prices()
    subset_expansion()
    with TemporaryDirectory() as folder:
        native_files(Path(folder))
