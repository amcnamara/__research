"""Attain glued checksum residues with few alternating-cycle changes from a reference matching."""

from dataclasses import dataclass
from itertools import count
from math import comb

from affine_selector_fourier_groups import affine_space
from cographic_local_normals import perfect_matching
from hidden_coordinate_faces_of_planar_matching_sources import zero_port
from matching_alias_rank_for_dense_gibbs_measurements import SplitContacts, attained_by_alias_rank, columns
from physical_gibbs_comparisons_on_signed_matching_sources import (
    MatchingSource, checked_queries, checksum, exact_one_rows, read_source)
from sound_difference_certificates_for_related_gibbs_queries import residue_indicator, restrict_bit


def set_bits(mask):
    while mask:
        bit = mask & -mask
        yield bit
        mask ^= bit


def complete_matching(graph, required=0, forbidden=0):
    """Complete a labeled partial matching, retaining parallel-edge identities."""
    all_edges = (1 << len(graph.edges))-1
    if (required | forbidden) & ~all_edges or required & forbidden:
        return None
    covered = 0
    for bit in set_bits(required):
        a, b = graph.edges[bit.bit_length()-1]
        pair = (1 << a) | (1 << b)
        if pair & covered:
            return None
        covered |= pair
    free = {v: j for j, v in enumerate(v for v in range(len(graph.incident)) if not (covered >> v) & 1)}
    neighbors = [set() for _ in free]
    labels = {}
    for e, (a, b) in enumerate(graph.edges):
        if (forbidden >> e) & 1 or a not in free or b not in free:
            continue
        a, b = free[a], free[b]
        neighbors[a].add(b)
        neighbors[b].add(a)
        labels.setdefault((a, b), 1 << e)
    if any(not row for row in neighbors):
        return None
    mate = ([next(iter(row)) for row in neighbors] if all(len(row) == 1 for row in neighbors)
            else perfect_matching(neighbors))
    if mate is None:
        return None
    return required | sum(labels[a, b] for a, b in enumerate(mate) if a < b)


def matching_for_word(graph, word):
    if type(word) is not int or not 0 <= word < 1 << len(graph.readout):
        raise ValueError("split reference word outside the printed width")
    forced = forbidden = 0
    for i, edge in enumerate(graph.readout):
        if ((word ^ graph.centers) >> i) & 1:
            if not edge:
                return None
            forced |= edge
        else:
            forbidden |= edge
    return complete_matching(graph, forced, forbidden)


def is_matching(graph, selected):
    return (type(selected) is int and 0 <= selected < 1 << len(graph.edges)
            and all((selected & inc).bit_count() == 1 for inc in graph.incident))


def alternating_cycles(graph, reference, target):
    """Return the connected components of the symmetric difference of two perfect matchings."""
    if not is_matching(graph, reference) or not is_matching(graph, target):
        raise ValueError("both edge sets must be perfect matchings of the split graph")
    difference = reference ^ target
    parts = []
    while difference:
        pending = difference & -difference
        cycle = 0
        while pending:
            bit = pending & -pending
            pending ^= bit
            a, b = graph.edges[bit.bit_length()-1]
            cycle |= bit
            pending |= difference & (graph.incident[a] | graph.incident[b]) & ~cycle
        parts.append(cycle)
        difference ^= cycle
    return tuple(parts)


def all_matching_cycles(graph, reference):
    """Return a cube covering all matchings, or None when some vertex has three allowed edges."""
    if not is_matching(graph, reference):
        raise ValueError("invalid reference for allowed-edge discovery")
    allowed = (1 << len(graph.edges))-1
    for inc in graph.incident:
        if (inc & allowed).bit_count() <= 2:
            continue
        realized = inc & reference
        for bit in set_bits(inc & allowed & ~reference):
            if complete_matching(graph, bit) is None:
                allowed ^= bit
            else:
                realized |= bit
                if realized.bit_count() > 2:
                    return None
    # Remaining components have degree at most two. Every even cycle alternates.
    # A path may still contain forbidden edges at its internal vertices and has a unique matching.
    remaining = set(range(len(graph.incident)))
    target = reference
    while remaining:
        root = min(remaining)
        remaining.remove(root)
        stack, component, cycle = [root], 0, True
        while stack:
            v = stack.pop()
            edges = graph.incident[v] & allowed
            component |= edges
            cycle = cycle and edges.bit_count() == 2
            for bit in set_bits(edges):
                a, b = graph.edges[bit.bit_length()-1]
                other = a ^ b ^ v
                if other in remaining:
                    remaining.remove(other)
                    stack.append(other)
        if cycle:
            target ^= component
    return alternating_cycles(graph, reference, target)


def sparse_word(dimension, coefficients):
    """A forced one halves the remaining nonzero Fourier support over the ternary field."""
    if not coefficients:
        return None
    word = 0
    for j in range(dimension):
        bit = 1 << j
        zero = restrict_bit(coefficients, bit, 0)
        if zero:
            coefficients = zero
        else:
            coefficients = restrict_bit(coefficients, bit, 1)
            word |= bit
    return word


@dataclass(frozen=True)
class CycleWitness:
    word: int
    matching: int
    flipped: tuple
    alias_rank: int
    characters: int


def attained_on_cycles(split, graph, reference, cycles, matrix, signs, offset):
    """Deterministic polynomial search on the supplied cube, including at extensive alias rank."""
    matrices, signs = checked_queries(split.original.variables, (matrix,), signs, offset)
    matrix, = matrices
    if not is_matching(graph, reference):
        raise ValueError("invalid reference matching")
    used, changes = 0, []
    x0 = graph.old_word(reference)
    cycles = tuple(cycles)
    for cycle in cycles:
        if used & cycle or alternating_cycles(graph, reference, reference ^ cycle) != (cycle,):
            raise ValueError("supply vertex-disjoint reference-alternating cycles")
        used |= cycle
        changes.append(graph.old_word(reference ^ cycle) ^ x0)
    origin = split.defects(x0)
    checks = columns([split.defects(delta) for delta in changes], len(split.masters))
    space = affine_space(len(cycles), [(row, (origin >> j) & 1) for j, row in enumerate(checks)])
    if space is None:
        return {}
    dimension, forms = space
    n = split.original.variables
    low = (1 << n) - 1
    masks, constants = [], []
    for row in matrix:
        form = (row >> n) ^ ((row & low & x0).bit_count() % 2)
        for delta, add in zip(changes, forms, strict=True):
            if (row & low & delta).bit_count() % 2:
                form ^= add
        masks.append(form >> 1)
        constants.append(form & 1)
    rank = len(cycles)-dimension
    found = {}
    for z in range(3):
        indicator = residue_indicator(masks, constants, signs, offset, z)
        free = sparse_word(dimension, indicator)
        if free is None:
            continue
        extended = (free << 1) | 1
        flips = tuple(c for c, form in zip(cycles, forms, strict=True) if (form & extended).bit_count() % 2)
        target = reference
        for cycle in flips:
            target ^= cycle
        raw = graph.old_word(target)
        old = raw & low
        if (not is_matching(graph, target) or split.defects(raw)
                or len(flips) > rank + len(indicator).bit_length()-1
                or checksum(old, n, matrix, signs, offset) != z
                or not all(any(((old >> (abs(v)-1)) & 1) == (v > 0) for v in row)
                           for row in split.original.clauses)):
            raise ArithmeticError("cycle restriction lost its glued witness, radius or original checksum")
        found[z] = CycleWitness(old, target, flips, rank, len(indicator))
    return found


def acquire_cycle_witnesses(source, matrix, signs, offset, rng, *, pins=None, split_reference=None, rounds=3):
    """Find a spanning cube from the graph when possible, otherwise use the general residue search."""
    split = SplitContacts.from_source(source)
    pins = dict(pins or {})
    prepared = split.prepare(pins)
    if prepared is None:
        return "empty", {}
    graph, _ = prepared
    reference = (complete_matching(graph) if split_reference is None
                 else matching_for_word(graph, split_reference))
    if reference is None:
        if split_reference is not None:
            raise ValueError("the supplied split word has no matching")
        return "empty", {}
    cube = all_matching_cycles(graph, reference)
    if cube is not None:
        return "all matchings", attained_on_cycles(split, graph, reference, cube, matrix, signs, offset)
    _, (initial,) = attained_by_alias_rank(source, (matrix,), signs, offset, rng, pins=pins, rounds=rounds)
    found = {}
    for z, old in initial.items():
        if z in found:
            continue
        target = matching_for_word(graph, split.equal_extension(old))
        if target is None:
            raise ArithmeticError("the verified original word lost its split matching")
        cube = alternating_cycles(graph, reference, target)
        nearby = attained_on_cycles(split, graph, reference, cube, matrix, signs, offset)
        if z not in nearby:
            raise ArithmeticError("the cube failed to retain its target residue")
        found.update(nearby)
    return "acquired target matchings", found


def zero_tree(leaves, fresh):
    """A connected read-two signed tree distributes a forced zero to each named leaf."""
    if not leaves:
        return []
    pending = list(leaves)
    scopes = []
    while len(pending) > 1:
        children = []
        for j in range(0, len(pending)-1, 2):
            parent = next(fresh)
            scopes.append((-parent, pending[j], pending[j+1]))
            children.append(parent)
        if len(pending) % 2:
            children.append(pending[-1])
        pending = children
    scopes.extend(zero_port(pending[0], *(next(fresh) for _ in range(4))))
    return scopes


def sharp_cycle_source(half, aliases):
    if type(half) is not int or half < 1 or type(aliases) is not int or aliases < 0:
        raise ValueError("one or more bits per block and a nonnegative alias count are required")
    fresh = count(1)
    spine = tuple(next(fresh) for _ in range(aliases+3))
    independent = [tuple(next(fresh) for _ in range(3)) for _ in range(2*half-1)]
    branches = [(spine[j+1], next(fresh), next(fresh)) for j in range(aliases)]
    paths = [spine, *independent, *branches]
    zeros, scopes = [], []
    for path in paths:
        for j, (a, b) in enumerate(zip(path, path[1:])):
            z = next(fresh)
            zeros.append(z)
            scopes.append((-a, b, z) if j == len(path)-2 else (a, -b, z))
    scopes.extend(zero_tree(zeros, fresh))
    n = next(fresh)-1
    source = read_source(tuple(c for p in scopes for c in exact_one_rows(p)), n)
    sites = [p[0]-1 for p in [spine, *independent]]
    dense = sum(1 << (v-1) for path in paths for v in path[-2:])
    rows, signs = [], []
    for block in range(2):
        for subset in range(1, 1 << half):
            select = sum(1 << sites[block*half+i] for i in range(half) if subset >> i & 1)
            rows.append(dense ^ select)
            signs.append((-1)**(1+half+subset.bit_count()) % 3)
    return source, tuple(rows), tuple(signs), 2


def radius_bound(width, rank):
    return rank + (1 + width + comb(width, 2)).bit_length()-1


@dataclass(frozen=True)
class IncidenceReprint:
    source: MatchingSource
    ports: tuple
    zeros: tuple

    def lift(self, word):
        if type(word) is not int or not 0 <= word < 1 << len(self.ports):
            raise ValueError("invalid original matching word")
        return sum(1 << (p-1) for i, group in enumerate(self.ports) if word >> i & 1 for p in group)

    def decode(self, word):
        return sum(((word >> (group[0]-1)) & 1) << i for i, group in enumerate(self.ports))

    def translate(self, row):
        """Use named original port representatives and the fixed zero guards in the actual matrix."""
        n = len(self.ports)
        if type(row) is not int or not 0 <= row < 1 << (n+1):
            raise ValueError("invalid original affine measurement")
        return (((row >> n) << self.source.variables) | sum(1 << (v-1) for v in self.zeros)
                | sum(1 << (group[0]-1) for i, group in enumerate(self.ports) if row >> i & 1))


def disjoint_packet_reprint(original, *, added_sites=0, equalities=()):
    """Separate packet choices from variable cycles, with optional forced-zero binary equalities."""
    if type(added_sites) is not int or added_sites < 0:
        raise ValueError("the number of added sites must be nonnegative")
    equalities = tuple(equalities)
    totals = [0]*original.variables
    for packet in original.packets:
        for site, _ in packet:
            totals[site] += 1
    if any(not 1 <= n <= 3 for n in totals):
        raise ValueError("each old site must meet one, two or three signed packets")
    totals.extend([0]*added_sites)
    for a, b in equalities:
        if a == b or any(type(i) is not int or not 0 <= i < len(totals) for i in (a, b)):
            raise ValueError("each equality needs two distinct named sites")
        totals[a] += 1
        totals[b] += 1
    if any(n == 0 for n in totals):
        raise ValueError("an added site must have a contact")
    # Give even a new degree-one vertex its own cycle and a separate logical contact.
    extra_ports = [i for i in range(original.variables, len(totals)) if totals[i] == 1]
    structural = sum(n for n in totals if n > 1) + 2*len(extra_ports)
    zeros = tuple(range(1, 1+structural+len(equalities)))
    fresh = count(len(zeros)+1)
    ports = [[] for _ in totals]
    scopes = []
    for packet in original.packets:
        row = []
        for site, flip in packet:
            port = next(fresh)
            ports[site].append(port)
            row.append(-port if flip else port)
        scopes.append(tuple(row))
    for (a, b), z in zip(equalities, zeros[structural:], strict=True):
        left, right = next(fresh), next(fresh)
        ports[a].append(left)
        ports[b].append(right)
        scopes.append((left, -right, z))
    for i in extra_ports:
        ports[i].append(next(fresh))
    guards = iter(zeros)
    for group in ports:
        if len(group) > 1:
            for a, b in zip(group, group[1:]+group[:1], strict=True):
                scopes.append((a, -b, next(guards)))
    scopes.extend(zero_tree(zeros, fresh))
    source = read_source(tuple(c for s in scopes for c in exact_one_rows(s)), next(fresh)-1)
    return IncidenceReprint(source, tuple(map(tuple, ports)), zeros)


def disagreement_groups(source, left, right):
    """Connected sets of changed old names that can be switched independently between two legal words."""
    if any(type(w) is not int or not 0 <= w < 1 << source.variables for w in (left, right)):
        raise ValueError("word outside the old source")
    changed = left ^ right
    neighbors = {b.bit_length()-1: set() for b in set_bits(changed)}
    for packet in source.packets:
        for word in (left, right):
            if sum(((word >> i) & 1) ^ sign for i, sign in packet) != 1:
                raise ValueError("the disagreement decomposition needs two legal words")
        switched = [i for i, _ in packet if (changed >> i) & 1]
        if switched:
            a, b = switched
            neighbors[a].add(b)
            neighbors[b].add(a)
    parts = []
    unvisited = set(neighbors)
    while unvisited:
        root = min(unvisited)
        unvisited.remove(root)
        stack, mask = [root], 0
        while stack:
            a = stack.pop()
            mask |= 1 << a
            for b in neighbors[a]:
                if b in unvisited:
                    unvisited.remove(b)
                    stack.append(b)
        parts.append(mask)
    return tuple(parts)
