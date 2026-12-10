"""Finite graph covers, rational noncommuting measurements and complete original SAT outputs."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import permutations, product
from math import factorial, lcm, prod
from pathlib import Path
from random import Random
from tempfile import TemporaryDirectory

import networkx as nx
import numpy as np

from check_fair_pair_packing_on_the_registered_sat_socket_geometry import cost
from check_fair_radius_one_rules_on_registered_sat_stars import scaled_socket
from check_growing_exterior_balls_on_registered_sat_stars import incumbent_word, literal_scores
from check_packed_numbered_words_on_physical_sat_conflicts import write_native
from check_received_rectangles_on_corrupted_signed_sat_rows import original_costs
from exact_exterior_sign_balance_on_the_complete_pivot_reduction import DEGREE
from one_shore_majorities_on_numbered_sat_stars import priced_banks
from packed_numbered_words_on_physical_sat_conflicts import PackedNative


def cover_count():
    """Gauge-fix a spanning tree of the triangle incidence graph and retain its monodromy."""
    count = 0
    for n in (2, 3, 4):
        arrangements = tuple(product((0, 1), repeat=n))
        table = Counter()
        for twist in permutations(range(n)):
            for x, y, z in product(arrangements, repeat=3):
                site_counts = (sum(x), sum(y), sum(z))
                types = []
                for left, right in ((x, y), (y, z), (z, tuple(x[i] for i in twist))):
                    values = Counter(2*a+b for a, b in zip(left, right))
                    types.append(tuple(values[j] for j in range(4)))
                table[site_counts, tuple(types)] += 1
        for (sites, types), observed in table.items():
            pairs = [factorial(n)//prod(factorial(x) for x in group) for group in types]
            spins = [factorial(n)//(factorial(t)*factorial(n-t)) for t in sites]
            assert F(observed, factorial(n)) == F(prod(pairs), prod(spins))
        assert sum(table.values()) == factorial(n)*2**(3*n)
        count += len(table)
    # Two sites with three common readouts. A twist enforces equal values across both sheets.
    feasible = []
    for a, b in product(tuple(product((0, 1), repeat=2)), repeat=2):
        if a == b and a == b[::-1]:
            feasible.append((a, b))
    assert len(feasible) == 2 and all(a[0] == a[1] for a, b in feasible)
    print("Random-cover type counts", count, "cyclic common-source states", len(feasible))


EYE = np.eye(2, dtype=object)
X = np.array([[0, 1], [1, 0]], dtype=object)
Z = np.array([[1, 0], [0, -1]], dtype=object)
DIM = (2, 4, 2, 2)
BIAS = F(199, 19801)
BASE_SCOPES = ((0, 1), (1, 2), (2, 3), (3, 0))


def measurements():
    leaf = (3*X+4*Z-4*BIAS*EYE) * (1/(5+4*BIAS))
    hub = (3*np.kron(Z, EYE)+4*np.kron(X, X)-3*BIAS*np.eye(4, dtype=object)) * (1/(5+3*BIAS))
    expected = np.kron(Z, EYE)
    assert (hub @ expected != expected @ hub).any()
    matrices = []
    scales = []
    for spin, dim in zip((leaf, hub, leaf, X), DIM):
        eye = np.eye(dim, dtype=object)
        effects = [(eye-spin)*F(1, 2), (eye+spin)*F(1, 2), eye]
        denom = lcm(*(F(x).denominator for mat in effects for x in mat.flat))
        matrices.append([[[int(denom*x) for x in row] for row in mat] for mat in effects])
        scales.append(denom)
    return matrices, scales


EFFECTS, SCALES = measurements()


def routing(perms, n):
    """Index independent GHZ and Bell copies; a factor sheet maps to its incident site sheet."""
    route = {}
    for sheet in range(n):
        a, b = (perms[0, v][sheet] for v in BASE_SCOPES[0])
        route[0, a] = (b, None)
        b, c = (perms[1, v][sheet] for v in BASE_SCOPES[1])
        route[2, c] = (b, None)
        route[1, sheet] = (sheet, sheet)
        route[3, sheet] = (None, n-1-sheet)
    return route


class SmallQuantumCover:
    """The pure state is sparse on four basis words per copy; all Born sums are rational."""

    def __init__(self, n, route, phase=1):
        self.nodes = sorted(route)
        self.denominator = 39602**n * prod(SCALES[v] for v, sheet in self.nodes)
        basis = []
        for bits in product((0, 1), repeat=2*n):
            labels = []
            for v, sheet in self.nodes:
                g, h = route[v, sheet]
                if g is None:
                    labels.append(bits[n+h])
                elif h is None:
                    labels.append(bits[g])
                else:
                    labels.append(2*bits[g]+bits[n+h])
            weight = prod((100, phase*99)[b] for b in bits[:n])
            basis.append((labels, weight))
        self.terms = []
        for left, left_weight in basis:
            for right, right_weight in basis:
                local = [tuple(EFFECTS[v][out][i][j] for out in (0, 1, 2))
                         for (v, sheet), i, j in zip(self.nodes, left, right)]
                self.terms.append((left_weight*right_weight, local))

    def probability(self, observed):
        outcomes = [observed.get(node, 2) for node in self.nodes]
        mass = sum(w*prod(m[o] for m, o in zip(local, outcomes)) for w, local in self.terms)
        return F(mass, self.denominator)


def law_on_one_copy(phase):
    route = routing({(p, v): (0,) for p, scope in enumerate(BASE_SCOPES) for v in scope}, 1)
    model = SmallQuantumCover(1, route, phase)
    law = {bits: model.probability({(v, 0): b for v, b in enumerate(bits)})
           for bits in product((0, 1), repeat=4)}
    assert all(p >= 0 for p in law.values()) and sum(law.values()) == 1
    assert all(sum(p for bits, p in law.items() if bits[v]) == F(1, 2) for v in range(4))
    return law


def marg(law, sites, word):
    return sum(p for bits, p in law.items() if tuple(bits[i] for i in sites) == tuple(word))


def check_quantum_covers():
    law, other = (law_on_one_copy(phase) for phase in (1, -1))
    corr = 12*(1-BIAS**2)/((5+4*BIAS)*(5+3*BIAS))
    for u, v in BASE_SCOPES:
        observed = sum(p*(1 if bits[u] == bits[v] else -1) for bits, p in law.items())
        assert observed == (corr if 1 in (u, v) else 0)
        assert all(marg(law, (u, v), bits) == marg(other, (u, v), bits)
                   for bits in product((0, 1), repeat=2))
    tv = sum(abs(p-other[bits]) for bits, p in law.items())/2
    assert tv > 0
    incidence = [(p, v) for p, edge in enumerate(BASE_SCOPES) for v in edge]
    direct = 0
    for mask in range(256):
        perms = {key: ((1, 0) if mask >> j & 1 else (0, 1)) for j, key in enumerate(incidence)}
        route = routing(perms, 2)
        for p in (0, 1):
            for i in range(2):
                assert len({route[v, perms[p, v][i]][0] for v in BASE_SCOPES[p]}) == 1
        if mask not in (0, 5, 27, 87, 184, 255):
            continue
        lifted = SmallQuantumCover(2, route)
        for p, scope in enumerate(BASE_SCOPES):
            for bits in product((0, 1), repeat=4):
                event = {(v, perms[p, v][i]): bits[2*i+j]
                         for i in range(2) for j, v in enumerate(scope)}
                expected = marg(law, scope, bits[:2])*marg(law, scope, bits[2:])
                assert lifted.probability(event) == expected
                direct += 1
    print("Lifted intact GHZ/Bell sources", 256, "full two-sheet Born marginals", direct,
          "sibling covariance", float(corr), "opposite-phase full TV", float(tv))
    return law, corr


def check_bipartite_finner():
    """Direct contraction of a triangle of Bell pairs and three joint binary effects."""
    hub = (3*np.kron(Z, EYE)+4*np.kron(X, X))*F(1, 5)
    eye = np.eye(4, dtype=object)
    effects = [(eye-hub)*F(1, 2), (eye+hub)*F(1, 2)]
    basis = [(2*a+b, 2*b+c, 2*c+a) for a, b, c in product((0, 1), repeat=3)]
    law = {bits: sum(prod(effects[out][i, j] for out, i, j in zip(bits, left, right))
                     for left, right in product(basis, repeat=2))/8
           for bits in product((0, 1), repeat=3)}
    assert sum(law.values()) == 1 and all(p >= 0 for p in law.values())
    assert all(marg(law, (v,), (1,)) == F(1, 2) for v in range(3))
    functions = list(product(range(3), repeat=2))
    for chosen in product(functions, repeat=3):
        mean = sum(p*prod(f[b] for f, b in zip(chosen, bits)) for bits, p in law.items())
        assert mean**2 <= prod(F(a*a+b*b, 2) for a, b in chosen)
    gamma = cost(15, 15)-F(15, 2*DEGREE)-F(45, 16)
    arity_threshold = (cost(15, 15)-F(45, 16))*2*DEGREE/15
    assert 2200 < arity_threshold < 2201
    colors = 60*(DEGREE-1)+1
    coefficient = gamma**2/(225*colors)
    assert coefficient > F(44236, 10**20)
    print("Bipartite quantum Finner expectations", len(functions)**3,
          "registered pair mean", float(gamma+F(45, 16)), "tail exponent", float(coefficient))


def signed_patches(rows):
    """Find four-site patches in the received degree-two print, retaining both real sibling pairs."""
    incidence = defaultdict(list)
    mate, literal_sign = {}, {}
    for p, a, b in rows:
        for lit, partner in ((a, b), (b, a)):
            site, pivot = abs(lit), abs(p)
            incidence[site].append(pivot)
            mate[pivot, site] = abs(partner)
            literal_sign[pivot, site] = 1 if lit > 0 else -1
    graph = nx.Graph()
    for site, endpoints in incidence.items():
        assert len(endpoints) == 2 and not graph.has_edge(*endpoints)
        graph.add_edge(*endpoints, site=site)
    parts = nx.bipartite.color(graph)
    used = set()
    patches = []
    for b, endpoints in sorted(incidence.items()):
        p, q = sorted(endpoints, key=lambda k: parts[k])
        a, c = mate[p, b], mate[q, b]
        groups = {p, q, *incidence[a], *incidence[c]}
        if used & groups:
            continue
        assert len(groups) == 4
        other = list(groups-{p, q})
        d = graph[other[0]][other[1]]['site']
        assert len({a, b, c, d}) == 4
        sign_a = -literal_sign[p, a]*literal_sign[p, b]
        sign_c = -literal_sign[q, b]*literal_sign[q, c]
        patches.append(((a, b, c, d), (sign_a, 1, sign_c, 1)))
        used.update(groups)
    assert len(patches) >= 6 and all(len(v) == 2 for v in incidence.values())
    return sorted(incidence), patches


def conditional_price(rows, patches, law, reverse, flip):
    roles = {site: (i, j, int(sign < 0) ^ int(reverse and j in (0, 2)) ^ flip)
             for i, (sites, signs) in enumerate(patches)
             for j, (site, sign) in enumerate(zip(sites, signs))}
    stars = defaultdict(list)
    for pv, a, b in rows:
        stars[abs(pv)].append((pv, a, b))
    total = F(0)
    for star in stars.values():
        fixed = sorted({abs(v) for _, a, b in star for v in (a, b) if abs(v) in roles})
        if not fixed:
            total += cost(15, 15)
            continue
        assert len(fixed) == 2 and roles[fixed[0]][0] == roles[fixed[1]][0]
        positions = [roles[v][1] for v in fixed]
        for bits in product((0, 1), repeat=2):
            weights = {v: b ^ roles[v][2] for v, b in zip(fixed, bits)}
            arms = [[], []]
            for pv, a, b in star:
                rates = [F(weights[abs(v)] == int(v < 0)) if abs(v) in weights else F(1, 2)
                         for v in (a, b)]
                arms[pv < 0].append(rates[0]*rates[1])
            total += marg(law, positions, bits)*priced_banks(arms)
    return total


def native_files(folder, law, correlation):
    raw = scaled_socket()
    n_rows = 0
    previous = None
    common_den = lcm(*(p.denominator for p in law.values()))
    weights = [(bits, int(p*common_den)) for bits, p in sorted(law.items())]
    gradient = 4*(cost(15, 15)-cost(14, 15))
    for decorated in (False, True):
        path = folder/f'entangled-{int(decorated)}.rows'
        digest = write_native(path, raw, decorated)
        wire = PackedNative(path)
        names, patches = signed_patches(wire.raw.rows)
        baseline = 120*cost(15, 15)
        improvement = len(patches)*gradient*correlation/2
        assert baseline-improvement < F(675, 2) < baseline+improvement
        for reverse, flip in product((0, 1), repeat=2):
            actual = conditional_price(wire.raw.rows, patches, law, reverse, flip)
            assert actual == baseline+(1 if reverse else -1)*improvement
        rng = Random(6107)
        scores = []
        split = None
        for trial in range(2048):
            random_bits = {v: rng.randrange(2) for v in names}
            tested = [dict(random_bits), dict(random_bits)]
            for sites, signs in patches:
                ticket = rng.randrange(common_den)
                for output, mass in weights:
                    if ticket < mass:
                        break
                    ticket -= mass
                for j, (site, bit, sign) in enumerate(zip(sites, output, signs)):
                    tested[0][site] = bit ^ int(sign < 0)
                    tested[1][site] = tested[0][site] ^ int(j in (0, 2))
            ordinary = tuple(original_costs(wire.raw.rows, bits) for bits in tested)
            separating = max(ordinary[0]) < F(675, 2) < min(ordinary[1])
            if trial < 6 or separating:
                verified = tuple(literal_scores(wire, bits) for bits in tested)
                assert verified == ordinary
                scores.append(verified)
            if separating and trial >= 5:
                split = trial
                break
        assert split is not None
        comparator = literal_scores(wire, incumbent_word(wire.raw.rows))
        assert comparator == (0, 0)
        record = len(patches), scores, comparator, split
        assert previous is None or previous == record
        previous = record
        n_rows += (4*len(scores)+2)*len(wire.rows)
        print(path.name, len(wire.rows), digest, "disjoint nontracial patches", len(patches),
              "two means", float(baseline-improvement), float(baseline+improvement),
              "literal draws", scores, "selected separating tape (zero based)", split,
              "incumbent", comparator, flush=True)
    print("Full literal word-clause evaluations", n_rows)


if __name__ == '__main__':
    cover_count()
    law, corr = check_quantum_covers()
    check_bipartite_finner()
    with TemporaryDirectory() as folder:
        native_files(Path(folder), law, corr)
