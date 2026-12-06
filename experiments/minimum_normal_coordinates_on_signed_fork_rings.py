"""Avoid signed binary flats using a minimum set of normal coordinates of bounded nullity."""

from collections import Counter
from itertools import combinations
from math import comb

from affine_tables_after_signed_fork_cycles import (contracted_fork_tables, lift_fork_bits,
                                                    received_fork_pair)
from binary_fork_projection_on_numbered_sat import fork_formula
from binary_low_services_on_numbered_sat import BinaryLowSource
from css_regular_recognition import linear_solve
from forest_phase_characters import basis
from identical_fork_requests_in_signed_sat_scopes import distinct_or_safe_word
from implication_pair_selection import solve_binary
from mixed_source_syndromes import fits, union
from rank_one_intertwiner_groups import kernel
from reading_forbidden_flats_between_signed_fork_cycles import forbidden_planes
from source_affine_word_search import greedy_basis, lift_good_clauses


def minimum_cover_with_limit(edges, limit):
    """Find a smallest ordinary vertex cover within the supplied number of vertices."""
    ordered = sorted(edges)
    for size in range(min(limit, len(ordered))+1):
        pending = [(ordered, ())]
        while pending:
            remaining, chosen = pending.pop()
            if not remaining:
                return set(chosen)
            if len(chosen) < size:
                for v in reversed(remaining[0]):
                    tail = [edge for edge in remaining if v not in edge]
                    pending.append((tail, (*chosen, v)))
    return None


def normal_dictionary(holes, limit, *, fixed_basis=False):
    """Return a minimum dictionary, optionally requiring the original weighted greedy basis."""
    if type(limit) is not int or limit < 0:
        raise ValueError("give a nonnegative limit on excess coordinates")
    planes = sorted({tuple(sorted(hole)) for hole in holes})
    if any(len(p) != 3 or not 0 < p[0] < p[1] or p[0] ^ p[1] != p[2] for p in planes):
        raise ValueError("expected a nonzero binary normal plane for each hole")
    active = {v for plane in planes for v in plane}
    rank = len(basis(active))
    if fixed_basis:
        selected = set(greedy_basis(holes))
        edges = {e for plane in planes for e in combinations(plane, 2) if selected.isdisjoint(e)}
        extra = minimum_cover_with_limit(edges, limit)
        if extra is None:
            raise ValueError("the chosen greedy basis requires more extra directions")
        return tuple(sorted(selected | extra))

    incidence = Counter(v for plane in planes for v in plane)
    shared = {v for v, n in incidence.items() if n > 1}
    mixed = [plane for plane in planes if any(v not in shared for v in plane)]
    profitable = shared.difference(v for plane in mixed for v in plane)
    edges = {e for plane in planes for e in combinations(plane, 2) if profitable.issuperset(e)}
    cover = minimum_cover_with_limit(edges, 4*limit)
    if cover is None:
        raise ValueError("the required cover exceeds four times the excess budget")
    selected = (shared - profitable) | cover
    for plane in mixed:
        needed = 2-len(selected.intersection(plane))
        selected.update([v for v in plane if v not in shared][:needed])
    if len(selected)-rank > limit:
        raise ValueError("the minimum normal dictionary exceeds the excess budget")
    return tuple(sorted(selected))


def word_with_fixed_coordinates(n, clauses, dependencies, pins, degree):
    """Search implication closures on an axis fiber with the stated residual codimension."""
    positive = solve_binary(n, clauses, pins)
    if positive is None:
        return None
    base = sum(1 << (v-1) for v in positive)

    def on_image(word):
        return not any((row & word).bit_count() % 2 for row in dependencies)

    if on_image(base):
        return base
    closures = [1 << i for i in range(n)]
    conflicts = [1 << (abs(v)-1) for v in pins]
    for row in clauses:
        a, b = sorted(-v if abs(v) in positive else v for v in row)
        if b < 0:
            conflicts.append((1 << (-a-1)) | (1 << (-b-1)))
        else:
            # At the base word all toggle bits are zero, so a is negative.
            closures[-a-1] |= 1 << (b-1)
    for j in range(n):
        for i in range(n):
            if closures[i] >> j & 1:
                closures[i] |= closures[j]
    for size in range(1, degree+1):
        for roots in combinations(closures, size):
            changed = union(roots)
            if fits(changed, conflicts) and on_image(base ^ changed):
                return base ^ changed
    return None


def short_plane_relations(holes, axes):
    """Eliminate each absent ray by one incident plane. Other plane equations have weight <= 4."""
    indices = {v: 1 << i for i, v in enumerate(axes)}
    representatives = dict(indices)
    for hole in holes:
        missing = hole.keys() - indices.keys()
        if missing:
            v, = missing
            a, b = hole.keys() & indices.keys()
            representatives.setdefault(v, indices[a] ^ indices[b])
    rows = []
    for a, b, c in holes:
        relation = representatives[a] ^ representatives[b] ^ representatives[c]
        if relation:
            rows.append(relation)
    return basis(rows)


def binary_word_on_image(axes, clauses, short=(), *, residual_limit=None):
    """Solve an acquired axis image, optionally capping its remaining long constraints."""
    dependencies = kernel(axes)
    degree = len(dependencies)-len(short)
    if residual_limit is not None and degree > residual_limit:
        raise ValueError("too many remaining independent parity equations")
    n = len(axes)
    support = union(short)
    full_search = sum(comb(n, j) for j in range(len(dependencies)+1))
    pinned_search = (1 << support.bit_count()) * sum(comb(n, j) for j in range(degree+1))
    if full_search <= pinned_search:
        return word_with_fixed_coordinates(n, clauses, dependencies, (), len(dependencies))
    # A model of the binary relaxation can already be in the image.
    plain = solve_binary(len(axes), clauses)
    if plain is None:
        return None
    candidate = sum(1 << (i-1) for i in plain)
    if all((row & candidate).bit_count() % 2 == 0 for row in dependencies):
        return candidate
    sites = [i for i in range(n) if support >> i & 1]
    for local in range(1 << len(sites)):
        word = sum(1 << i for j, i in enumerate(sites) if local >> j & 1)
        if any((row & word).bit_count() % 2 for row in short):
            continue
        pins = [i+1 if word >> i & 1 else -(i+1) for i in sites]
        found = word_with_fixed_coordinates(len(axes), clauses, dependencies, pins, degree)
        if found is not None:
            return found
    return None


def coordinate_solution(equations, holes, axes, *, residual_limit=None):
    indices = {v: i for i,v in enumerate(axes, 1)}
    clauses = []
    for hole in holes:
        pair = sorted(indices.keys() & hole.keys())[:2]
        if len(pair) != 2:
            raise ValueError("the supplied coordinates miss a normal plane")
        clauses.append(tuple(-indices[v] if hole[v] else indices[v] for v in pair))
    word = binary_word_on_image(axes, clauses, short_plane_relations(holes, axes),
                                residual_limit=residual_limit)
    if word is None:
        return None
    solution = linear_solve([*equations, *((v, word >> i & 1) for i,v in enumerate(axes))])
    if solution is None:
        raise ArithmeticError("the axis image did not lift through the acquired equations")
    return solution


def read_domains(formula):
    contracted = contracted_fork_tables(formula)
    if contracted is None:
        return None
    names, fixed, excluded = contracted
    flats = forbidden_planes(excluded)
    if flats is None:
        return None
    equations, events = flats
    holes = [{a: i, b: j, a ^ b: i ^ j} for ((a, i), (b, j)) in events]
    return names, fixed, equations, holes


def priced_fork_word(counts, limit, *, fixed_basis=False, residual_limit=None):
    """With a fixed basis, also price the archived heuristic on the holes its basis covers."""
    if type(limit) is not int or limit < 0:
        raise ValueError("give a nonnegative limit on excess coordinates")
    source = BinaryLowSource(Counter(counts))
    form = fork_formula(source)
    data = read_domains(form)
    if data is None:
        return None
    names, pure, equations, holes = data
    try:
        axes = normal_dictionary(holes, limit, fixed_basis=fixed_basis)
    except ValueError:
        if not fixed_basis:
            raise
        # This is the earlier published partial solver, with its original tie choices.
        measured = {v for h in holes for v in h}
        width = max(v.bit_length() for v in measured)
        chart = (0, tuple(1 << i for i in range(width)))
        seed = lift_good_clauses(chart, holes, greedy_basis(holes))
        if seed is None:
            return None
        solution = linear_solve([*equations, *((v, (v & seed).bit_count() % 2) for v in measured)])
        if solution is None:
            raise ArithmeticError("the relaxed axis assignment did not lift")
        bits = {v: pure.get(abs(k), solution >> abs(k) & 1) ^ (k < 0) for v,k in names.items()}
        relaxed = source.match({h: source.highs[h].maximal[bits[i]]
                                for i,h in enumerate(form.variables, 1)})
        if source.cost(relaxed) == 0:
            return relaxed
        return min((relaxed, distinct_or_safe_word(counts)), key=source.cost)
    solution = coordinate_solution(equations, holes, axes, residual_limit=residual_limit)
    if solution is None:
        return None
    bits = lift_fork_bits(form, names, pure, solution)
    old = source.match({h: source.highs[h].maximal[bits[i]] for i,h in enumerate(form.variables, 1)})
    if source.cost(old):
        raise ArithmeticError("an exact coordinate solution failed a named old clause")
    return old


def dependent_fork_numbered_pair(printed, repetitions, limit=1, *, fixed_basis=False, residual_limit=None):
    """A None excess limit uses a logarithmic budget and requires a fixed residual limit."""
    if residual_limit is not None and (type(residual_limit) is not int or residual_limit < 0):
        raise ValueError("give a nonnegative residual rank limit")
    if limit is None:
        if residual_limit is None:
            raise ValueError("give a residual rank limit for logarithmic excess")
        printed = tuple(printed)
        limit = len(printed).bit_length()
    if type(limit) is not int or limit < 0:
        raise ValueError("give a nonnegative excess limit")
    def choose(counts):
        return priced_fork_word(counts, limit, fixed_basis=fixed_basis, residual_limit=residual_limit)

    label = "fixed basis extension" if fixed_basis else "minimum coordinate dictionary"
    return received_fork_pair(printed, repetitions, choose, label)
