"""Find the realizable alias-defect hull and return original words for each dense checksum."""

from collections import Counter, deque
from dataclasses import dataclass

from affine_selector_fourier_groups import affine_space
from cographic_local_normals import perfect_matching
from decoding_one_correlated_batch_of_native_gibbs_means import ternary_field
from input_pivots_for_projective_witness_tensors import independent_indices as field_independent_indices
from omitted_parity_matching import independent_indices
from physical_gibbs_comparisons_on_signed_matching_sources import (
    MatchingSource, WeightedMatchings, checked_queries, checksum, digit_intervals, exact_one_rows,
    matching_graph, native_counts, printer_width, read_endpoint_word)
from sound_difference_certificates_for_related_gibbs_queries import reduce_mod_three


def columns(forms, dimension):
    """Transpose bit-packed rows into the requested ordered columns."""
    return tuple(sum(((row >> j) & 1) << i for i, row in enumerate(forms))
                 for j in range(dimension))


@dataclass(frozen=True)
class SplitContacts:
    original: MatchingSource
    source: MatchingSource
    masters: tuple

    @classmethod
    def from_source(cls, original, *, singletons=None):
        """Take consecutive pairs, with optional singleton occurrence choices at triple contacts."""
        n = original.variables
        singletons = dict(singletons or {})
        counts = Counter(i for packet in original.packets for i, _ in packet)
        if any(counts[i] != 3 or type(index) is not int or not 0 <= index < 3
               for i, index in singletons.items()):
            raise ValueError("a singleton choice names one of three distinct contacts")
        seen = [0] * n
        current = list(range(n))
        packets, masters = [], []
        for packet in original.packets:
            sites = []
            for site, flip in packet:
                if site in singletons:
                    assigned = site
                    if seen[site] == singletons[site]:
                        assigned = n + len(masters)
                        masters.append(site)
                else:
                    if seen[site] and seen[site] % 2 == 0:
                        current[site] = n + len(masters)
                        masters.append(site)
                    assigned = current[site]
                sites.append((assigned, flip))
                seen[site] += 1
            packets.append(tuple(sites))
        clauses = tuple(row for packet in packets for row in exact_one_rows(
            tuple(-(site+1) if flip else site+1 for site, flip in packet)))
        source = MatchingSource(clauses, n + len(masters), tuple(packets), ())
        return cls(original, source, tuple(masters))

    def defects(self, split_word):
        n = self.original.variables
        return sum((((split_word >> (n+j)) ^ (split_word >> site)) & 1) << j
                   for j, site in enumerate(self.masters))

    def equal_extension(self, old_word):
        n = self.original.variables
        return old_word | sum(((old_word >> site) & 1) << (n+j)
                              for j, site in enumerate(self.masters))

    def prepare(self, pins):
        """Use necessary parity equations to propagate pins before building the matching graph."""
        n = self.original.variables
        if any(type(i) is not int or not 0 <= i < n or b not in (0, 1) for i, b in pins.items()):
            raise ValueError("invalid original-site pin")
        equations = [(sum(1 << i for i, _ in p), 1 ^ (sum(b for _, b in p) % 2))
                     for p in self.source.packets]
        for i, master in enumerate((*range(n), *self.masters)):
            if master in pins:
                equations.append((1 << i, pins[master]))
        space = affine_space(self.source.variables, equations)
        if space is None:
            return None
        _, forms = space
        forced = {i: f for i, f in enumerate(forms) if f < 2}
        graph = matching_graph(self.source, forced, local_slack=True)
        if graph is None:
            return None
        for i, edge in enumerate(graph.readout):
            if edge == 0 and i not in forced:
                equations.append((1 << i, (graph.centers >> i) & 1))
        space = affine_space(self.source.variables, equations)
        if space is None:
            return None
        _, forms = space
        upper = tuple((forms[n+j] ^ forms[site]) >> 1 for j, site in enumerate(self.masters))
        return graph, upper


def matching_reference(graph):
    adjacency = [set() for _ in graph.incident]
    for a, b in graph.edges:
        adjacency[a].add(b)
        adjacency[b].add(a)
    mate = perfect_matching(tuple(tuple(sorted(row)) for row in adjacency))
    if mate is None:
        return None
    chosen = {}
    for e, (a, b) in enumerate(graph.edges):
        if mate[a] == b and a not in chosen:
            chosen[a] = chosen[b] = 1 << e
    reference = sum(chosen[a] for a in range(len(mate)) if a < mate[a])
    colors = {}
    for root in range(len(mate)):
        if root in colors:
            continue
        colors[root] = 0
        stack = [root]
        while stack:
            v = stack.pop()
            for u in adjacency[v]:
                if u not in colors:
                    colors[u] = 1 ^ colors[v]
                    stack.append(u)
                elif colors[u] == colors[v]:
                    return reference, None
    arcs = {v: [] for v in colors if not colors[v]}
    for e, (a, b) in enumerate(graph.edges):
        bit = 1 << e
        if reference & bit:
            continue
        if colors[a]:
            a, b = b, a
        arcs[a].append((mate[b], bit ^ chosen[b]))
    return reference, arcs


def odd_alternating_cycle(arcs, red):
    """A globally shortest directed closed walk of odd red parity is a simple cycle."""
    best_length = None
    best_change = None
    for start in arcs:
        todo = deque([(start, 0, 0, 0)])
        seen = {(start, 0)}
        while todo:
            site, parity, length, change = todo.popleft()
            if best_length is not None and length + 1 >= best_length:
                break
            for nxt, flip in arcs[site]:
                bit = parity ^ ((red & flip).bit_count() % 2)
                if nxt == start and bit:
                    best_length, best_change = length + 1, change ^ flip
                    break
                if (nxt, bit) not in seen:
                    seen.add((nxt, bit))
                    todo.append((nxt, bit, length + 1, change ^ flip))
    return best_change


def random_point(graph, rng):
    degree = 2
    while 3**degree < 12 * max(1, len(graph.incident)):
        degree += 1
    field = ternary_field(degree)
    return WeightedMatchings(graph, field, [rng.getrandbits(field.q.bit_length()-1) for _ in graph.edges])


def multiply_character_test(terms, mask, negative):
    """Multiply by 1 + (-1)^negative times the given parity character in characteristic three."""
    out = Counter(terms)
    for character, coefficient in terms.items():
        out[character ^ mask] += -coefficient if negative else coefficient
    return reduce_mod_three(out)


@dataclass(frozen=True)
class DefectHull:
    words: tuple
    origin: int
    directions: tuple
    pivots: tuple
    certified: bool

    def contains_zero(self):
        return len(tuple(independent_indices((*self.directions, self.origin)))) == len(self.directions)


def learn_hull(split, graph, upper, rng, rounds):
    """Each direction has an actual matching witness. A bipartite graph gives exact parity tests."""
    initial = matching_reference(graph)
    if initial is None:
        return None
    reference, arcs = initial
    base_word = graph.old_word(reference)
    origin = split.defects(base_word)
    directions, words = [], [base_word]
    width = len(split.masters)
    n = split.original.variables
    edge_forms = tuple(graph.readout[site] ^ graph.readout[n+j] for j, site in enumerate(split.masters))
    upper_rank = len(tuple(independent_indices(upper)))
    while len(directions) < upper_rank:
        dim, forms = affine_space(width, [(row, 0) for row in directions])
        normal_basis = columns([f >> 1 for f in forms], dim)
        for normal in normal_basis:
            edge_mask = upper_form = 0
            for j in range(width):
                if normal >> j & 1:
                    edge_mask ^= edge_forms[j]
                    upper_form ^= upper[j]
            if not upper_form:
                continue
            word = None
            if arcs is not None:
                change = odd_alternating_cycle(arcs, edge_mask)
                if change is not None:
                    word = graph.old_word(reference ^ change)
            else:
                # Ask for parity opposite to the reference on these edges.
                want = 1 ^ ((reference & edge_mask).bit_count() % 2)
                indicator = multiply_character_test({0: 1}, edge_mask, want)
                for _ in range(rounds):
                    word = random_point(graph, rng).witness(indicator)
                    if word is not None:
                        break
            if word is not None:
                direction = split.defects(word) ^ origin
                if not (normal & direction).bit_count() % 2:
                    raise ArithmeticError("parity witness did not leave the current defect hull")
                directions.append(direction)
                words.append(word)
                break
        else:
            break
    pivots = tuple(independent_indices(columns(directions, width)))
    return DefectHull(tuple(words), origin, tuple(directions), pivots,
                      arcs is not None or len(directions) == upper_rank)


def attained_by_alias_rank(source, matrices, signs, offset, rng, *, pins=None, rounds=3, rank_budget=None,
                          singletons=None):
    """Return the acquired hull and one independently verified original word per attained residue."""
    matrices, signs = checked_queries(source.variables, matrices, signs, offset)
    if type(rounds) is not int or rounds < 1 or (
            rank_budget is not None and (type(rank_budget) is not int or rank_budget < 0)):
        raise ValueError("invalid matching trial count or rank budget")
    pins = dict(pins or {})
    split = SplitContacts.from_source(source, singletons=singletons)
    prepared = split.prepare(pins)
    attained = tuple({} for _ in matrices)
    if prepared is None:
        return None, attained
    graph, upper = prepared
    hull = learn_hull(split, graph, upper, rng, rounds)
    if hull is None or not hull.contains_zero():
        return hull, attained
    if rank_budget is not None and len(hull.directions) > rank_budget:
        raise ValueError("the acquired matching defect rank exceeds the budget")
    n = source.variables
    low = (1 << n) - 1
    filters = []
    for matrix in matrices:
        lifted = tuple((row & low) | ((row >> n) << split.source.variables) for row in matrix)
        tests = []
        for indicator in graph.filters(lifted, signs, offset):
            for j in hull.pivots:
                site, alias = split.masters[j], n+j
                mask = graph.readout[alias] ^ graph.readout[site]
                constant = ((graph.centers >> alias) ^ (graph.centers >> site)) & 1
                indicator = multiply_character_test(indicator, mask, constant)
            tests.append(indicator)
        filters.append(tests)
    for _ in range(rounds):
        point = random_point(graph, rng)
        for matrix, tests, found in zip(matrices, filters, attained, strict=True):
            for residue, test in enumerate(tests):
                if residue in found or not test:
                    continue
                word = point.witness(test)
                if word is None or split.defects(word):
                    continue
                old = word & low
                if any((old >> i) & 1 != bit for i, bit in pins.items()) or not all(
                        any(((old >> (abs(v)-1)) & 1) == (v > 0) for v in row)
                        for row in source.clauses) or checksum(old, n, matrix, signs, offset) != residue:
                    raise ArithmeticError("the returned word failed the pinned original signed checksum")
                found[residue] = old
    return hull, attained


def report_from_alias_endpoints(rows, read, public_probes, frame, rng, *, rounds=3, rank_budget=None):
    if len(public_probes) != frame.bits:
        raise ValueError("one endpoint marker per input bit is required")
    source, matrix, signs, offset = frame.decode(read_endpoint_word(read, public_probes))
    hull, (found,) = attained_by_alias_rank(source, (matrix,), signs, offset, rng,
                                           rounds=rounds, rank_budget=rank_budget)
    category = min(found, default=2)
    bounds = digit_intervals(rows, *native_counts(rows, read, printer_width(rows, read)))
    return sum(bounds[category]) / 2, hull, found


def component_options(graph, reference, cutoff):
    """List each small component's labeled matchings. Paths and even cycles need no size bound."""
    rest = set(range(len(graph.incident)))
    parts = []
    while rest:
        root = min(rest)
        rest.remove(root)
        vertices, stack = [root], [root]
        edges = 0
        while stack:
            site = stack.pop()
            new = graph.incident[site] & ~edges
            edges |= new
            while new:
                bit = new & -new
                a, b = graph.edges[bit.bit_length()-1]
                other = a ^ b ^ site
                if other in rest:
                    rest.remove(other)
                    vertices.append(other)
                    stack.append(other)
                new ^= bit
        if max(graph.incident[v].bit_count() for v in vertices) <= 2:
            selected = reference & edges
            cycle = all(graph.incident[v].bit_count() == 2 for v in vertices)
            options = (selected, selected ^ edges) if cycle else (selected,)
        elif len(vertices) <= cutoff:
            def enumerate_local(uncovered):
                if not uncovered:
                    yield 0
                    return
                v = (uncovered & -uncovered).bit_length()-1
                candidates = graph.incident[v]
                while candidates:
                    bit = candidates & -candidates
                    a, b = graph.edges[bit.bit_length()-1]
                    pair = (1 << a) | (1 << b)
                    if uncovered & pair == pair:
                        for tail in enumerate_local(uncovered ^ pair):
                            yield bit | tail
                    candidates ^= bit
            options = tuple(enumerate_local(sum(1 << v for v in vertices)))
        else:
            raise ValueError("matching component exceeds the local enumeration bound")
        parts.append((edges, options))
    return parts


def attained_on_matching_components(source, matrices, signs, offset, *, pins=None, cutoff=8, singletons=None):
    """Exact alternative when every component is a path, an even cycle, or of bounded size."""
    matrices, signs = checked_queries(source.variables, matrices, signs, offset)
    if type(cutoff) is not int or cutoff < 0:
        raise ValueError("invalid component enumeration bound")
    pins = dict(pins or {})
    split = SplitContacts.from_source(source, singletons=singletons)
    prepared = split.prepare(pins)
    found = tuple({} for _ in matrices)
    if prepared is None:
        return None, found
    graph, _ = prepared
    initial = matching_reference(graph)
    if initial is None:
        return None, found
    reference, _ = initial
    parts = component_options(graph, reference, cutoff)
    base_word = graph.old_word(reference)
    origin = split.defects(base_word)
    alternatives = [graph.old_word((reference & ~edges) | selection)
                    for edges, options in parts for selection in options]
    directions = [split.defects(word) ^ origin for word in alternatives]
    indices = tuple(independent_indices(directions))
    basis = tuple(directions[i] for i in indices)
    pivots = tuple(independent_indices(columns(basis, len(split.masters))))
    hull = DefectHull((base_word, *(alternatives[i] for i in indices)), origin, basis, pivots, True)
    if not hull.contains_zero():
        return hull, found
    n = source.variables
    low = (1 << n)-1
    roots = sorted({split.masters[j] for j in pivots})
    characters = set()
    for matrix in matrices:
        lifted = tuple((row & low) | ((row >> n) << split.source.variables) for row in matrix)
        for indicator in graph.filters(lifted, signs, offset):
            characters.update(indicator)
    characters = sorted(characters)
    for label in range(1 << len(roots)):
        fixed = {site: (label >> j) & 1 for j, site in enumerate(roots)}
        required = forbidden = 0
        for i, master in enumerate((*range(n), *split.masters)):
            if master not in fixed:
                continue
            selected = fixed[master] ^ ((graph.centers >> i) & 1)
            if selected and not graph.readout[i]:
                break
            if selected:
                required |= graph.readout[i]
            else:
                forbidden |= graph.readout[i]
        else:
            if required & forbidden:
                continue
            prefixes = [0]
            for edges, options in parts:
                need = required & edges
                viable = [choice for choice in options if choice & need == need and not choice & forbidden]
                children = [prefix | choice for prefix in prefixes for choice in viable]
                vectors = ([2 if (child & c).bit_count() % 2 else 1 for c in characters] for child in children)
                prefixes = [children[j] for j in field_independent_indices(vectors, 3)]
                if not prefixes:
                    break
            for choice in prefixes:
                word = graph.old_word(choice)
                old = word & low
                if split.defects(word) or any((old >> i) & 1 != b for i, b in pins.items()) or not all(
                        any(((old >> (abs(v)-1)) & 1) == (v > 0) for v in row) for row in source.clauses):
                    raise ArithmeticError("component witness failed the original pinned source")
                for matrix, answer in zip(matrices, found, strict=True):
                    answer.setdefault(checksum(old, n, matrix, signs, offset), old)
    return hull, found
