"""Check weighted POVM reductions and quantum pivot sources at both original SAT verifiers."""

from fractions import Fraction
from itertools import product
from math import comb
from pathlib import Path
from random import Random
from tempfile import TemporaryDirectory

import networkx as nx
import numpy as np
from sympy import I, Matrix, Rational, diag, eye, kronecker_product, simplify, trace, zeros

from check_fair_pair_packing_on_the_registered_sat_socket_geometry import cost
from check_fair_radius_one_rules_on_registered_sat_stars import scaled_socket
from check_gaussian_witnesses_on_signed_ordinary_triples import sqrt_bounds
from check_packed_numbered_words_on_physical_sat_conflicts import write_native
from check_sources_shared_by_all_sites_of_a_signed_sat_pivot import (
    disjoint_owners, fallback_owners, incumbent, priced_outputs, shared_draw,
    signed_fallback, star_incidence,
)
from exact_exterior_sign_balance_on_the_complete_pivot_reduction import DEGREE
from packed_numbered_words_on_physical_sat_conflicts import PackedNative

F = Fraction
R = Rational


def tensor_order(bits):
    return sum(bit << (len(bits) - 1 - i) for i, bit in enumerate(bits))


def lift(operator, slot, n):
    return kronecker_product(*(operator if j == slot else eye(2) for j in range(n)))


def switches(n, controls):
    matrix = zeros(1 << n)
    for bits in product((0, 1), repeat=n):
        out = list(bits)
        for a, b in controls:
            out[b] ^= out[a]
        matrix[tensor_order(out), tensor_order(bits)] = 1
    return matrix


def rotations():
    return (eye(2), Matrix([[R(3, 5), R(-4, 5)], [R(4, 5), R(3, 5)]]),
            Matrix([[R(3, 5), 4*I/5], [4*I/5, R(3, 5)]]))


def effective(effect, states, keep):
    """Contract every factor except keep in its actual local state, with complex indices."""
    n = len(states)
    other = [i for i in range(n) if i != keep]
    result = zeros(2)
    for a, b in product(range(1 << n), repeat=2):
        left = [(a >> (n-1-i)) & 1 for i in range(n)]
        right = [(b >> (n-1-i)) & 1 for i in range(n)]
        value = effect[a, b]
        for i in other:
            value *= states[i][right[i], left[i]]
        result[left[keep], right[keep]] += value
    return result.applyfunc(simplify)


def cone_effects():
    unitaries = rotations()
    states = [eye(2)/2, unitaries[1]*diag(1, 0)*unitaries[1].H,
              unitaries[2]*diag(R(1, 4), R(3, 4))*unitaries[2].H]
    probes = [Matrix(2, 2, lambda i, j: int((i, j) == (a, b)))
              for a, b in product(range(2), repeat=2)]
    circuit = kronecker_product(unitaries[2], unitaries[1], unitaries[2]) * switches(3, ((0, 1), (1, 2)))
    effects = [circuit * d * circuit.H for d in
               (diag(0, 0, 1, 1, 0, 1, 0, 1), diag(1, R(1, 4), 0, R(3, 4), R(1, 2), 1, R(2, 3), 0))]
    count = singular = noncommuting = strict = 0
    for shift in range(3):
        local = [states[(i+shift) % 3] for i in range(3)]
        tau = kronecker_product(*local)
        for effect in effects:
            mean = simplify(trace(tau * effect))
            total = 0
            for p, state in enumerate(local):
                one = effective(effect, local, p)
                assert one == one.H and one.is_positive_semidefinite and (eye(2)-one).is_positive_semidefinite
                noncommuting += int(state * one != one * state)
                singular += int(state.det() == 0)
                centered = one - mean * eye(2)
                total += simplify(trace(state * centered**2))
                for probe in probes:
                    left = trace(tau * lift(probe.H, p, 3) * effect)
                    right = trace(state * probe.H * one)
                    assert simplify(left - right) == 0
                    count += 1
            norm = simplify(trace(tau * (effect - mean * eye(8))**2))
            assert 0 <= total <= norm <= mean*(1 - mean)
            strict += int(bool(total < norm))
    assert min(singular, noncommuting, strict) > 0
    print('Exact weighted matrix-unit tests', count, 'singular reductions', singular,
          'noncommuting reductions', noncommuting, 'strict projection sums', strict, flush=True)


def kron(items):
    result = np.array([1.0])
    for item in items:
        result = np.kron(result, item)
    return result


def as_array(matrix):
    return np.asarray(matrix.tolist(), dtype=complex)


def joint_spectra():
    """Independently trace six qubits, then compare a three-site spectral mixture."""
    rotations_here = rotations()
    central = np.zeros(8, dtype=complex)
    central[0], central[-1] = 0.6, 0.8j
    rotated = kron([as_array(r) for r in rotations_here]) @ central
    rho = np.outer(rotated, rotated.conj())
    local_states = [rotations_here[j]*diag(x, 1-x)*rotations_here[j].H
                    for j, x in enumerate((R(1), R(1, 5), R(2, 3)))]
    raw = kron([rho, *map(as_array, local_states)])
    order = [0, 3, 1, 4, 2, 5]
    state = raw.reshape([2]*12).transpose(order + [i+6 for i in order]).reshape(64, 64)
    checked = differing = 0
    gap = 0
    for setting in range(8):
        effects, reduced, eigenvalues, eigenvectors = [], [], [], []
        for j in range(3):
            unit = kronecker_product(rotations_here[(setting+j) % 3], rotations_here[(j+2) % 3])
            unit = switches(2, ((1, 0),)) * unit * switches(2, ((0, 1),))
            effect = unit * diag(0, R(1, 5), R(3, 5), 1) * unit.H
            if setting >> j & 1:
                effect = eye(4) - effect
            one = effective(effect, [eye(2)/2, local_states[j]], 0)
            effects.append(as_array(effect))
            reduced.append(as_array(one))
            values, vectors = np.linalg.eigh(reduced[-1])
            eigenvalues.append(values)
            eigenvectors.append(vectors)
        basis = kron(eigenvectors)
        spec = np.real(np.diag(basis.conj().T @ rho @ basis))
        assert abs(sum(spec)-1) < 1e-12 and min(spec) > -1e-12
        product_means = [np.trace(rho @ kron([reduced[i] if i == j else np.eye(2)
                                               for i in range(3)])).real for j in range(3)]
        for word in product((0, 1), repeat=3):
            op = kron([e if bit else np.eye(4)-e for e, bit in zip(effects, word)])
            true = np.trace(state @ op).real
            linear = np.trace(rho @ kron([e if bit else np.eye(2)-e
                                          for e, bit in zip(reduced, word)])).real
            mix = np.dot(spec, kron([a if bit else 1-a for a, bit in zip(eigenvalues, word)]))
            direct_product = np.prod([m if bit else 1-m for m, bit in zip(product_means, word)])
            gap = max(gap, abs(true-direct_product))
            differing += int(abs(true-direct_product) > 1e-8)
            assert abs(true-linear) < 1e-12 and abs(true-mix) < 1e-12
            checked += 1
    assert differing and gap > 1e-4
    print('Six-qubit full outcomes', checked, 'correlated atoms', differing,
          'largest private-product error', float(gap), flush=True)


def parity_price():
    mu, target = cost(15, 15), F(45, 16)
    tie = sum(F(comb(14, j)*3**(14-j), 4**14)**2 for j in range(15))
    coefficient = tie / 16
    assert mu-coefficient/2 < target < mu+coefficient/2
    # Independent calculation of the signed four-bit coefficient by all literal assignments.
    histogram = [F(comb(14, j)*3**(14-j), 4**14) for j in range(15)]
    measured = F(0)
    for bits in product((0, 1), repeat=4):
        local = sum(min(i+bits[0]*bits[1], j+bits[2]*bits[3])*a*b
                    for i, a in enumerate(histogram) for j, b in enumerate(histogram))
        measured += (-1)**sum(bits) * local / 16
    assert measured == coefficient
    # Every marginal on at most three sites of a four-arm phase is uniform in either sector.
    for sign in (0, 1):
        support = [x for x in product((0, 1), repeat=4) if sum(x) % 2 == sign]
        for missing in range(4):
            assert len({x[:missing]+x[missing+1:] for x in support}) == 8
    d = DEGREE
    colors = 1 + (60*(d-1))**2
    pure = mu - F(885, 2*d)
    joint = mu * (1 - 2/sqrt_bounds(d)[0])
    exp_pure = 2*(pure-target)**2 / (225*colors)
    exp_joint = 2*(joint-target)**2 / (225*(colors+d*d))
    assert exp_pure > F(391, 10**26) and exp_joint > F(519, 10**27)
    print('Four-literal coefficient', coefficient, 'paired full means', float(mu-coefficient/2),
          float(mu+coefficient/2), 'registered exponents', float(exp_pure), float(exp_joint), flush=True)
    return coefficient


def commuting_replacement():
    """Compare one simultaneous classical replacement against the full Bell-source triangle."""
    qubit_rotations = list(map(as_array, rotations()))
    controlled = as_array(switches(2, ((0, 1),)))
    outcomes = list(product((0, 1), repeat=3))
    count = 0
    for setting in range(5):
        sources, effects, bases, responses = [], [], [], []
        for site in range(3):
            psi = np.array([1, 0, 0, (-1)**(site+setting)], dtype=complex) / np.sqrt(2)
            psi = kron([qubit_rotations[(site+1)%3], qubit_rotations[(setting+site)%3]]) @ psi
            sources.append(np.outer(psi, psi.conj()))
            rotation = kron([qubit_rotations[(setting+2*site)%3], qubit_rotations[(site+1)%3]])
            unit = controlled @ rotation @ controlled
            effect = unit @ np.diag([0, .2, .6, 1.]) @ unit.conj().T
            effects.append(effect)
            sub = effect.reshape(2, 2, 2, 2)
            left, right = np.trace(sub, axis1=1, axis2=3)/2, np.trace(sub, axis1=0, axis2=2)/2
            vectors = []
            for local in (left, right):
                values, vec = np.linalg.eigh(local)
                assert values[1] - values[0] > 1e-5
                vectors.append(vec)
            bases.append(vectors)
            change = kron(vectors)
            responses.append(np.real(np.diag(change.conj().T @ effect @ change)))
        raw = kron(sources).reshape([2]*12)
        order = [5, 0, 1, 2, 3, 4]
        full = raw.transpose(order + [q+6 for q in order]).reshape(64,64)
        born = {word: np.trace(full @ kron([e if x else np.eye(4)-e
                                            for e,x in zip(effects,word)])).real for word in outcomes}
        weights = []
        for i in range(3):
            change = kron([bases[i][1], bases[(i+1)%3][0]])
            weights.append(np.real(np.diag(change.conj().T @ sources[i] @ change)))
        replaced = {word: 0.0 for word in outcomes}
        for labels in product(range(4), repeat=3):
            weight = np.prod([w[k] for w,k in zip(weights,labels)])
            means = [responses[i][2*(labels[i-1]%2) + labels[i]//2] for i in range(3)]
            for word in outcomes:
                replaced[word] += weight * np.prod([m if x else 1-m for m,x in zip(means,word)])
        assert abs(sum(replaced.values())-1) < 1e-12
        for i in range(3):
            for a,b in product((0,1), repeat=2):
                diff = sum(born[word]-replaced[word] for word in outcomes
                           if (word[i],word[(i+1)%3]) == (a,b))
                assert abs(diff) < 1e-12
                count += 1
    # A product of noncommuting local margins need not survive the same dephasing.
    x, z = Matrix([[0,1],[1,0]]), diag(1,-1)
    effect = (eye(4) + (kronecker_product(x,eye(2)) + kronecker_product(eye(2),x)
                         + kronecker_product(z,z))/4)/2
    pure = diag(1,0)
    reduced = effective(effect,[pure,pure],0)
    reflected = (x+z) * pure * (x+z)/2
    dephased = (pure+reflected)/2
    assert reduced == (eye(2)+(x+z)/4)/2 and reduced*pure != pure*reduced
    assert trace(effect * kronecker_product(pure,pure)) == R(5,8)
    assert trace(effect * kronecker_product(dephased,dephased)) == R(21,32)
    print('Simultaneous classical replacement marginals', count, 'noncommuting control', '5/8 vs 21/32', flush=True)


def bell_triangle():
    """Full six-qubit contractions of three independent two-party GHZ sources on a cycle."""
    edges = [(0, 1), (1, 2), (0, 2)]
    count = 0
    for phases in product((0, 1), repeat=3):
        normalizer = 0
        for labels in product(range(4), repeat=3):
            a = tuple(x >> 1 for x in labels)
            b = tuple(x & 1 for x in labels)
            amplitude = 0
            for z in product((0, 1), repeat=3):
                if all(z[u] ^ z[v] == bit for (u, v), bit in zip(edges, b)):
                    sign = sum(x*y for x, y in zip(z, phases)) + sum(a[e]*z[u] for e,(u,_) in enumerate(edges))
                    amplitude += (-1)**sign
            actual = F(amplitude**2, 64)
            feasible = (sum(a)-sum(phases)) % 2 == 0 and sum(b) % 2 == 0
            assert actual == (F(1, 16) if feasible else 0)
            normalizer += actual
            count += 1
        assert normalizer == 1
    print('Complete signed Bell triangle atoms', count, flush=True)


def ghz_four_word(stars, sites, selected, sector, rng):
    # X-readout bits of a positive/negative GHZ on the chosen four, in literal coordinates.
    word = {site: rng.randrange(2) for site in sorted(sites)}
    for p in selected:
        pair = [next(row for row in stars[p] if (row[0] < 0) == negative) for negative in (False, True)]
        marked = [x for _, a, b in pair for x in (a, b)]
        parity = sum(word[abs(x)] ^ (x < 0) for x in marked) % 2
        word[abs(marked[-1])] ^= parity ^ sector
    return word


def bell_word(sites, rng, phases):
    """Draw all local Bell labels from product GHZ sources, then use one unsharp binary effect."""
    graph = nx.Graph()
    for v, incident in sites.items():
        u, w = sorted(incident)
        graph.add_edge(u, w, exterior=v)
    labels = {p: rng.randrange(2) for p in sorted(graph)}
    x_parity = {v: rng.randrange(2) for v in sorted(sites)}
    for component in nx.connected_components(graph):
        edges = [d['exterior'] for _, _, d in graph.subgraph(component).edges(data=True)]
        total = sum(x_parity[v] for v in edges) + sum(phases[p] for p in component)
        x_parity[min(edges)] ^= total % 2
    code = {}
    emitted = {}
    for v, endpoints in sites.items():
        u, w = endpoints
        a, b = x_parity[v], labels[u] ^ labels[w]
        code[v] = a, b
        emitted[v] = int(rng.randrange(4) < (4, 0, 1, 3)[2*a+b])
    assert sum(a for a, _ in code.values()) % 2 == sum(phases.values()) % 2
    for cycle in nx.cycle_basis(graph):
        assert sum(code[graph[u][v]['exterior']][1]
                   for u, v in zip(cycle, cycle[1:]+cycle[:1])) % 2 == 0
    return emitted, x_parity


def native(folder):
    coefficient = parity_price()
    for family, source in (('socket', scaled_socket()), ('fallback', signed_fallback(60))):
        readings = []
        for decorated in (False, True):
            path = folder/(family+('-decorated.rows' if decorated else '-bare.rows'))
            digest = write_native(path, source, decorated)
            wire = PackedNative(path)
            stars, sites = star_incidence(wire.raw.rows)
            rng = Random(232901)
            controls = {}
            if family == 'socket':
                picked = {pivot for pivot, _ in disjoint_owners(stars).values()}
                assert 2*len(picked) == len(stars) == 120
                for sector in (0, 1):
                    mean = cost(15,15)*len(stars) + (-1)**sector * len(picked)*coefficient
                    draws = [priced_outputs(wire, ghz_four_word(stars,sites,sorted(picked),sector,rng))
                             for _ in range(5)]
                    controls['four-GHZ phase '+str(sector)] = float(mean), draws
                phases = {p: rng.randrange(2) for p in sorted(stars)}
                words = [bell_word(sites,rng,phases) for _ in range(4)]
                controls['full local Bell measurement'] = [priced_outputs(wire,x) for x,_ in words]
                controls['Bell X parity'] = [priced_outputs(wire,a) for _,a in words]
            else:
                # Measuring a common independent GHZ in Z reproduces each received block bit.
                owners = fallback_owners(wire.raw.rows)
                costs = [priced_outputs(wire,shared_draw(sites,owners,rng)) for _ in range(6)]
                assert costs == [(0,0)] * 6
                controls['measured fallback GHZ blocks'] = costs
            controls['old signed fork'] = incumbent(wire)
            assert controls['old signed fork'] == ('odd literal triples',(0,0))
            print(path.name,digest,len(wire.rows),controls,flush=True)
            readings.append(controls)
        assert readings[0] == readings[1]


if __name__ == '__main__':
    cone_effects()
    joint_spectra()
    commuting_replacement()
    bell_triangle()
    with TemporaryDirectory() as tmp:
        native(Path(tmp))
