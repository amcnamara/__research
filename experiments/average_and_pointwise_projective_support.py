"""Predict the average bit on signed affine cores and recover a residue from pointwise bits."""

from collections import defaultdict
from itertools import combinations, permutations, product
from math import isqrt

from counting_witnesses_from_prime_field_scores import integer_from_residues
from input_pivots_for_projective_witness_tensors import signed_quotient
from pinned_gate_sign_cnf import zero_pad_rows
from semantic_walsh_rank import parity, solve_equations
from source_affine_word_search import affine_closure, dual_holes, greedy_basis
from typical_projective_scores_of_three_cnf import bounded_occurrence_core, ternary_padded_formula


class DirectionBudgetExceeded(ValueError):
    pass


def affine_core_count(rows, order, direction_budget, pins=()):
    """Count unweighted witnesses and lift one, enumerating independent directions of live holes."""
    if direction_budget < 0:
        raise ValueError("expected a nonnegative direction bound")
    rows, order = tuple(rows), tuple(order)
    mapping, packets = signed_quotient(rows, order)
    if packets is None:
        return 0, None, 0
    roots = sorted({root for root, _ in mapping.values()} - {0})
    position = {v: j for j, v in enumerate(roots)}
    clauses = []
    for scope, forbidden in packets.items():
        mask = sum(1 << position[v] for v in scope)
        for bad in forbidden:
            clauses.append((mask, sum(bit << position[v] for v, bit in zip(scope, bad))))
    for name, bit in pins:
        root, flip = mapping[name]
        if bit not in (0, 1):
            raise ValueError("a coordinate pin needs a Boolean value")
        required = bit ^ flip
        if root:
            mask = 1 << position[root]
            clauses.append((mask, 0 if required else mask))
        elif required:
            return 0, None, 0
    chart = affine_closure(clauses, len(roots))
    if chart is None:
        return 0, None, 0
    origin, kernel = chart
    holes = dual_holes(clauses, chart)
    basis = greedy_basis(holes)
    if len(basis) > direction_budget:
        raise DirectionBudgetExceeded("live forbidden corners exceed the affine direction budget")
    count, witness = 0, None
    for bits in product((0, 1), repeat=len(basis)):
        latent, _ = solve_equations(zip(basis, bits), len(kernel))
        if any(all(parity(latent & ray) == b for ray, b in hole.items()) for hole in holes):
            continue
        count += 1 << (len(kernel)-len(basis))
        if witness is None:
            root_bits = origin
            for i, vector in enumerate(kernel):
                if latent >> i & 1:
                    root_bits ^= vector
            decoded = {v: ((root_bits >> position[r] & 1) if r else 0) ^ flip
                       for v, (r, flip) in mapping.items()}
            witness = sum(decoded[v] << i for i, v in enumerate(order))
            assert all(any(decoded[abs(lit)] == int(lit > 0) for lit in row) for row in rows)
    return count, witness, len(basis)


def _registered_core_size(total):
    low, high = 0, total
    while low < high:
        middle = (low+high)//2
        if middle**3 < total:
            low = middle+1
        else:
            high = middle
    if low**3 != total or low < 17:
        raise ValueError("expected a registered cubic padding size")
    return low-16


def registered_prime(core_size):
    p = 32*(core_size+16)+1
    while any(p % d == 0 for d in range(3, isqrt(p)+1, 2)):
        p += 2
    return p


def _signed_path_word(scopes, corners):
    by_pair = defaultdict(list)
    for scope in scopes:
        for pair in combinations(scope, 2):
            by_pair[pair].append(scope)
    adjacent = {scope: [] for scope in scopes}
    for pair_scopes in by_pair.values():
        if len(pair_scopes) > 2:
            return None
        if len(pair_scopes) == 2:
            a, b = pair_scopes
            adjacent[a].append(b)
            adjacent[b].append(a)
    ends = [scope for scope in scopes if len(adjacent[scope]) <= 1]
    if not ends or any(len(a) > 2 for a in adjacent.values()):
        return None
    chain = [ends[0]]
    while True:
        following = [s for s in adjacent[chain[-1]] if len(chain) == 1 or s != chain[-2]]
        if not following:
            break
        chain.append(following[0])
    if len(chain) != len(scopes):
        return None
    gauge = dict(zip(chain[0], next(iter(corners[chain[0]]))))
    for scope in chain[1:]:
        corner = next(iter(corners[scope]))
        shift = {gauge[v] ^ bit for v, bit in zip(scope, corner) if v in gauge}
        if len(shift) != 1:
            return None
        flip, = shift
        gauge.update((v, bit ^ flip) for v, bit in zip(scope, corner))
    for start in permutations(chain[0]):
        sequence = list(start)
        seen = set(start)
        for scope in chain[1:]:
            fresh = set(scope) - seen
            if len(fresh) != 1 or not set(sequence[-2:]).issubset(scope):
                break
            v, = fresh
            sequence.append(v)
            seen.add(v)
        else:
            return {v: gauge[v] ^ (i % 2) for i, v in enumerate(sequence)}
    return None


def signed_padded_layouts(rows, names):
    """Find each valid core split together with a satisfying assignment of its exterior."""
    rows, names = tuple(rows), set(names)
    n = _registered_core_size(len(names))
    d = len(names)-n-3
    corners = defaultdict(set)
    occurrences = defaultdict(list)
    scopes = []
    for row in rows:
        scope = tuple(sorted(map(abs, row)))
        if len(scope) != 3 or len(set(scope)) != 3 or not set(scope) <= names:
            raise ValueError("expected proper signed ternary rows")
        scopes.append(scope)
        corners[scope].add(tuple(int(-v in row) for v in scope))
        for v in scope:
            occurrences[v].append(scope)
    if any(len(uses) > 8 for uses in occurrences.values()):
        raise ValueError("the registered occurrence bound is eight")
    nae = {scope for scope, bad in corners.items()
           if len(bad) == 2 and all(x != y for x, y in zip(*bad))}
    nae_at = defaultdict(list)
    for scope in nae:
        for v in scope:
            nae_at[v].append(scope)
    path, path_names = None, set()
    while nae:
        start = nae.pop()
        stack, component, sites = [start], {start}, set()
        while stack:
            for v in stack.pop():
                if v in sites:
                    continue
                sites.add(v)
                for other in nae_at[v]:
                    if other in nae:
                        nae.remove(other)
                        component.add(other)
                        stack.append(other)
        if len(sites) == d:
            path, path_names = component, sites
            break
    path_word = _signed_path_word(path, corners) if path is not None and len(path) == d-2 else None
    if path_word is None:
        raise ValueError("no signed consecutive padding path of the registered length")
    mixed = [row for row, scope in zip(rows, scopes) if scope not in path and not path_names.isdisjoint(scope)]
    if len(mixed) != 1 or len(set(map(abs, mixed[0])) & path_names) != 1:
        raise ValueError("expected the unique clause joining the path")
    join, = mixed
    join_scope = tuple(sorted(map(abs, join)))
    for lit in join:
        v = abs(lit)
        if v in path_names:
            continue
        for pads in set(occurrences[v]):
            if len(corners[pads]) != 7:
                continue
            if {s for w in pads for s in occurrences[w] if s != pads} != {join_scope}:
                continue
            if len(set(join_scope) & set(pads)) != 1:
                continue
            allowed, = (w for w in product((0, 1), repeat=3) if w not in corners[pads])
            if allowed[pads.index(v)] != int(lit > 0):
                continue
            core = names - path_names - set(pads)
            if len(core) != n:
                continue
            core_rows = [r for r, s in zip(rows, scopes) if core.issuperset(s)]
            yield sorted(core), core_rows, {**path_word, **dict(zip(pads, allowed))}


def signed_padded_cores(rows, names):
    """Find every valid core split on the registered signed print, without a supplied layout."""
    for order, core_rows, _ in signed_padded_layouts(rows, names):
        yield order, core_rows


def predict_signed_padded_bit(rows, names, direction_budget):
    """Read the cubic print with no supplied core subset, layout, activities or witness."""
    for order, core_rows in signed_padded_cores(rows, names):
        try:
            count, _, _ = affine_core_count(core_rows, order, direction_budget)
        except DirectionBudgetExceeded:
            continue
        return bool(count)
    raise ValueError("no recognized core at the requested affine direction budget")


def residue_from_pointwise_bits(prime, weights, nonzero):
    """Use only exact support queries. At full coordinate pins the promised tensor is Boolean."""
    points = list(weights)
    if not nonzero(tuple(points)):
        return 0
    scale = 1
    for i, (a, b) in enumerate(weights):
        points[i] = (0, 1)
        if not nonzero(tuple(points)):
            points[i] = (1, 0)
            scale = scale*a % prime
            continue
        for t in range(prime):
            points[i] = (1, t)
            if not nonzero(tuple(points)):
                scale = scale*(b-t*a) % prime
                break
        else:
            raise ValueError("a nonzero linear form must have a projective zero")
        points[i] = (0, 1)
    return scale


def permanent_host(side):
    """A fixed subcubic graph per matrix shape, with all row-column edges first in row order."""
    if side < 1:
        raise ValueError("expected a nonempty permanent instance")
    length = 2*side-1
    edges = [(i*length+2*j, (side+j)*length+2*i) for i in range(side) for j in range(side)]
    edges.extend((v*length+t, v*length+t+1) for v in range(2*side) for t in range(length-1))
    return 2*side*length, edges


def flow_source(vertices, edges, charges, extra_triples=0):
    """Print a binary incidence syndrome with deterministic zero pads on low-degree vertices."""
    if len(charges) != vertices or any(b not in (0, 1) for b in charges) or extra_triples < 0:
        raise ValueError("expected one binary syndrome per vertex")
    at = [[] for _ in range(vertices)]
    for e, (v, w) in enumerate(edges, 1):
        if not 0 <= v < vertices or not 0 <= w < vertices or v == w:
            raise ValueError("expected loopless named edges")
        at[v].append(e)
        at[w].append(e)
    sites, rows = len(edges), []
    for incident, b in zip(at, charges):
        if len(incident) > 3:
            raise ValueError("expected a subcubic graph")
        if len(incident) < 3:
            zeros = tuple(range(sites+1, sites+4))
            sites += 3
            rows.extend(zero_pad_rows(zeros))
            incident = incident + list(zeros[:3-len(incident)])
        rows.extend(tuple(-v if bit else v for v, bit in zip(incident, bits))
                    for bits in product((0, 1), repeat=3) if sum(bits) % 2 != b)
    for _ in range(extra_triples):
        rows.extend(zero_pad_rows(range(sites+1, sites+4)))
        sites += 3
    return rows, sites


def compiled_flow_core(vertices, edges, charges, extra_triples=0):
    """Compile a connected degree-eight syndrome with designated edge copies."""
    rows, sites = flow_source(vertices, edges, charges, extra_triples)
    first = {}
    for physical, lit in enumerate((v for row in rows for v in row), 1):
        first.setdefault(abs(lit), physical)
    core, size, join = bounded_occurrence_core(rows, sites)
    return core, size, join, [first[e] for e in range(1, len(edges)+1)]


def registered_moduli(initial_size, edges, stride=93):
    """Iterate the actual registered primes on an arithmetic progression of physical core sizes."""
    if stride < 1:
        raise ValueError("registered core sizes must increase")
    modulus, previous, q = 1, None, 0
    while modulus <= 1 << edges:
        p = registered_prime(initial_size+stride*q)
        if p != previous:
            yield q, p
            modulus *= p
            previous = p
        q += 1


def coefficient_from_values(values, power, prime):
    """Newton interpolation at 0,1,... using the successive binomial polynomials."""
    differences = list(values)
    if len(values) > prime:
        raise ValueError("distinct evaluation points are required")
    coefficient, basis = 0, [1]
    for j in range(len(values)):
        if power < len(basis):
            coefficient = (coefficient + differences[0]*basis[power]) % prime
        differences = [(b-a) % prime for a, b in zip(differences, differences[1:])]
        if differences:
            inverse = pow(j+1, -1, prime)
            basis = [(a-j*b)*inverse % prime for a, b in zip([0]+basis, basis+[0])]
    return coefficient


def matching_residue(vertices, edge_count, prime, edge_support, disabled=()):
    if vertices % 2 or vertices//2 > edge_count:
        return 0
    if prime <= edge_count:
        raise ValueError("field must allow interpolation through the full edge degree")
    disabled = set(disabled)
    values = [residue_from_pointwise_bits(prime, [(1, 0 if e in disabled else z) for e in range(edge_count)],
                                          edge_support) for z in range(edge_count+1)]
    return coefficient_from_values(values, vertices//2, prime)


def printed_edge_support(prime, core, size, join, representatives, oracle):
    """Submit ordinary registered rows and full site activities at every query."""
    total = (size+16)**3
    if registered_prime(size) != prime:
        raise ValueError("the prime must be the one registered for this cubic print")
    printed = ternary_padded_formula(core, size, total, join)
    pin = ((1, 0), (0, 1))
    base = [(1, 1)]*size + [pin[i % 2] for i in range(total-size-3)] + [pin[0]]*3

    def support(points):
        for name, point in zip(representatives, points, strict=True):
            base[name-1] = point
        return bool(oracle(prime, printed, tuple(base)))
    return support


def permanent_from_pointwise_bits(matrix, oracle):
    if not matrix:
        return 1
    side = len(matrix)
    if any(len(row) != side or any(value not in (0, 1) for value in row) for row in matrix):
        raise ValueError("expected a square zero-one permanent instance")
    vertices, edges = permanent_host(side)
    disabled = [i*side+j for i, row in enumerate(matrix) for j, value in enumerate(row) if not value]
    charge = [1]*vertices
    first = compiled_flow_core(vertices, edges, charge)
    primes, residues = [], []
    for q, prime in registered_moduli(first[1], len(edges)):
        core, size, join, names = compiled_flow_core(vertices, edges, charge, q) if q else first
        support = printed_edge_support(prime, core, size, join, names, oracle)
        residues.append(matching_residue(vertices, len(edges), prime, support, disabled))
        primes.append(prime)
    return integer_from_residues(primes, residues)
