"""Find every attainable Gibbs checksum on a signed exact-one source by weighted Pfaffians."""

from collections import defaultdict
from dataclasses import dataclass
from itertools import combinations

from decoding_one_correlated_batch_of_native_gibbs_means import ternary_field
from learning_pfaffian_signs_on_actual_matchings import alternating_elimination
from mask_only_estimates_for_sparse_physical_checks import digit_intervals, native_counts, printer_width
from physical_gibbs_categories_in_the_endpoint_names import read_endpoint_word
from reprinting_ordinary_loss_at_binary_rank import proper_rows
from signed_degree_factor_prediction import UnsupportedPackets, signed_degree_list
from sound_difference_certificates_for_related_gibbs_queries import residue_indicator


@dataclass(frozen=True)
class MatchingSource:
    clauses: tuple
    variables: int
    packets: tuple
    shared: tuple


def read_source(clauses, variables):
    rows, variables = proper_rows(clauses, variables)
    if variables < 1:
        raise ValueError("a positive old width is required")
    forbidden = defaultdict(set)
    for row in rows:
        ordered = sorted(row, key=abs)
        forbidden[tuple(map(abs, ordered))].add(tuple(int(lit < 0) for lit in ordered))
    packets = []
    contacts = [0]*variables
    for scope, bad in sorted(forbidden.items()):
        flips, degrees = signed_degree_list(scope, bad)
        if degrees != (1,):
            raise UnsupportedPackets("a signed exact-one truth table is required on each used scope")
        packet = tuple((name-1, bit) for name, bit in zip(scope, flips, strict=True))
        packets.append(packet)
        for name, _ in packet:
            contacts[name] += 1
    return MatchingSource(rows, variables, tuple(packets), tuple(i for i,c in enumerate(contacts) if c > 2))


@dataclass(frozen=True)
class MatchingGraph:
    edges: tuple
    incident: tuple
    centers: int
    readout: tuple

    def old_word(self, selected):
        return self.centers ^ sum(int(bool(selected & bit)) << i for i,bit in enumerate(self.readout))

    def filters(self, matrix, signs, offset):
        masks, constants = [], []
        n = len(self.readout)
        for row in matrix:
            if type(row) is not int or not 0 <= row < 1 << (n+1):
                raise ValueError("invalid affine measurement on the old word")
            mask = 0
            for i, edge in enumerate(self.readout):
                if row >> i & 1:
                    mask ^= edge
            masks.append(mask)
            constants.append((row >> n) ^ ((row & self.centers).bit_count() % 2))
        return tuple(residue_indicator(masks, constants, signs, offset, j) for j in range(3))


def matching_graph(source, fixed, *, local_slack=False):
    """Propagate fixed port values and compile the remaining local choices to perfect matchings."""
    pins = dict(fixed)
    if any(not 0 <= i < source.variables or v not in (0,1) for i,v in pins.items()):
        raise ValueError("invalid old-site pin")
    if any(i not in pins for i in source.shared):
        raise ValueError("pin every old name meeting more than two scopes")
    while True:
        before = len(pins)
        for packet in source.packets:
            used = sum(pins[i] ^ flip for i,flip in packet if i in pins)
            remaining = [(i,flip) for i,flip in packet if i not in pins]
            if used > 1 or (not used and not remaining):
                return None
            if used == 1 or len(remaining) == 1:
                for i,flip in remaining:
                    pins[i] = flip ^ int(used == 0)
        if len(pins) == before:
            break

    ends = [[] for _ in range(source.variables)]
    vertices = 0
    for packet in source.packets:
        remaining = [(i,flip) for i,flip in packet if i not in pins]
        if remaining:
            for i,flip in remaining:
                ends[i].append((vertices, flip))
            vertices += 1
    edges, slack = [], []
    readout = [0]*source.variables
    centers = sum(bit << i for i,bit in pins.items())
    for i, occurrences in enumerate(ends):
        if i in pins:
            continue
        readout[i] = 1 << len(edges)
        if not occurrences:
            edges.extend([(vertices, vertices+1)]*2)
            vertices += 2
            continue
        first, flip = occurrences[0]
        centers |= flip << i
        if len(occurrences) == 1:
            edges.append((first, vertices))
            slack.append(vertices)
            vertices += 1
            continue
        (second, other_flip) = occurrences[1]
        if flip == other_flip:
            edges.append((first, second))
        else:
            edges.extend(((first, vertices), (second, vertices)))
            vertices += 1
    if local_slack and slack:
        # Independent raw components may complete their optional vertices separately.
        neighbors = [[] for _ in range(vertices)]
        for a, b in edges:
            neighbors[a].append(b)
            neighbors[b].append(a)
        optional = set(slack)
        seen = set()
        for root in slack:
            if root in seen:
                continue
            seen.add(root)
            pending, local, size = [root], [], 0
            while pending:
                a = pending.pop()
                size += 1
                if a in optional:
                    local.append(a)
                for b in neighbors[a]:
                    if b not in seen:
                        seen.add(b)
                        pending.append(b)
            if size % 2:
                local.append(vertices)
                vertices += 1
            edges.extend(combinations(local, 2))
    else:
        if slack and vertices % 2:
            slack.append(vertices)
            vertices += 1
        edges.extend(combinations(slack, 2))
    edges = tuple((min(a,b), max(a,b)) for a,b in edges)
    incident = [0]*vertices
    for index,(a,b) in enumerate(edges):
        incident[a] |= 1 << index
        incident[b] |= 1 << index
    return MatchingGraph(edges, tuple(incident), centers, tuple(readout))


def checksum(word, variables, matrix, signs, offset):
    full = word | (1 << variables)
    return (offset + sum(sign*((row & full).bit_count() % 2)
                         for row,sign in zip(matrix, signs, strict=True))) % 3


class WeightedMatchings:
    def __init__(self, graph, field, weights):
        self.graph = graph
        self.field = field
        self.weights = tuple(weights)
        if len(self.weights) != len(graph.edges):
            raise ValueError("each edge needs a field weight")
        self.cache = {}

    def pfaffian(self, support, character):
        key = (support, character & support)
        if key not in self.cache:
            field = self.field
            size = len(self.graph.incident)
            matrix = [[0]*size for _ in range(size)]
            for i,((a,b),weight) in enumerate(zip(self.graph.edges, self.weights, strict=True)):
                if support >> i & 1:
                    term = field.neg(weight) if character >> i & 1 else weight
                    matrix[a][b] = field.add(matrix[a][b], term)
                    matrix[b][a] = field.neg(matrix[a][b])
            self.cache[key] = alternating_elimination(matrix, field.add, field.mul, field.neg, field.inv)
        return self.cache[key]

    def evaluate(self, support, indicator):
        value = 0
        for character, coefficient in indicator.items():
            term = self.pfaffian(support, character)
            value = self.field.add(value, term if coefficient == 1 else self.field.neg(term))
        return value

    def witness(self, indicator):
        """At a nonzero evaluation keep one nonzero summand at each exposed vertex."""
        graph = self.graph
        support = (1 << len(graph.edges))-1
        if not self.evaluate(support, indicator):
            return None
        covered = selected = 0
        for vertex, incident in enumerate(graph.incident):
            if covered >> vertex & 1:
                continue
            options = incident & support
            while options:
                bit = options & -options
                a,b = graph.edges[bit.bit_length()-1]
                child = (support & ~(graph.incident[a] | graph.incident[b])) | bit
                if self.evaluate(child, indicator):
                    support = child
                    covered |= (1 << a) | (1 << b)
                    selected |= bit
                    break
                options ^= bit
            else:
                raise ArithmeticError("a nonzero matching sum lost all its incident branches")
        return graph.old_word(selected)


def checked_queries(variables, matrices, signs, offset):
    matrices, signs = tuple(tuple(matrix) for matrix in matrices), tuple(signs)
    if variables < 1 or not matrices or not signs or offset not in (0,1,2) or any(a not in (1,2) for a in signs):
        raise ValueError("nonempty queries and nonzero ternary coefficients are required")
    if any(len(matrix) != len(signs) for matrix in matrices):
        raise ValueError("all queries use the same coefficient vector")
    if any(type(x) is not int or not 0 <= x < 1 << (variables+1)
           for matrix in matrices for x in matrix):
        raise ValueError("affine measurement outside the old width")
    return matrices, signs


def attained_categories(source, matrices, signs, offset, rng, *, rounds=2, shared_budget=0):
    """Return old witnesses for attained residues, with per-residue miss probability at most 12^-rounds."""
    matrices, signs = checked_queries(source.variables, matrices, signs, offset)
    if type(rounds) is not int or rounds < 1 or len(source.shared) > shared_budget:
        raise ValueError("insufficient trials or shared-name budget")
    attained = tuple({} for _ in matrices)
    for assignment in range(1 << len(source.shared)):
        pins = {site: (assignment >> j) & 1 for j,site in enumerate(source.shared)}
        graph = matching_graph(source, pins)
        if graph is None or len(graph.incident) % 2:
            continue
        degree = 2
        while 3**degree < 12*max(1, len(graph.incident)):
            degree += 1
        field = ternary_field(degree)
        filters = [graph.filters(matrix, signs, offset) for matrix in matrices]
        for _ in range(rounds):
            weights = [rng.getrandbits(field.q.bit_length()-1) for _ in graph.edges]
            point = WeightedMatchings(graph, field, weights)
            for matrix, indicators, found in zip(matrices, filters, attained, strict=True):
                for trit, indicator in enumerate(indicators):
                    if trit in found:
                        continue
                    word = point.witness(indicator)
                    if word is None:
                        continue
                    if checksum(word, source.variables, matrix, signs, offset) != trit or not all(
                            any(((word >> (abs(lit)-1)) & 1) == (lit > 0) for lit in row)
                            for row in source.clauses):
                        raise ArithmeticError("the decoded word failed the original signed verifier")
                    found[trit] = word
            if all(len(found) == 3 for found in attained):
                return attained
    return attained


@dataclass(frozen=True)
class RecordFrame:
    variables: int
    scopes: int
    measurements: int

    @property
    def bits(self):
        return self.scopes*(self.variables+3) + self.measurements*(self.variables+2) + 2

    def encode(self, source, matrix, signs, offset):
        if (source.variables, len(source.packets), len(matrix)) != (
                self.variables, self.scopes, self.measurements):
            raise ValueError("the signed source and query must fit the public frame")
        fields = []
        for packet in source.packets:
            fields.append((sum(1 << i for i,_ in packet), self.variables))
            fields.append((sum(flip << j for j,(_,flip) in enumerate(packet)), 3))
        for row,sign in zip(matrix, signs, strict=True):
            fields.extend(((row, self.variables+1), (sign-1, 1)))
        fields.append((offset, 2))
        data = 0
        for value, width in reversed(fields):
            if not 0 <= value < (1 << width):
                raise ValueError("a frame value exceeds its field")
            data = (data << width) | value
        return data

    def decode(self, data):
        if self.variables < 1 or self.scopes < 0 or self.measurements < 1 or not 0 <= data < 1 << self.bits:
            raise ValueError("invalid record frame")

        def take(width):
            nonlocal data
            value = data % (1 << width)
            data >>= width
            return value

        clauses = []
        scopes = set()
        for _ in range(self.scopes):
            mask, center = take(self.variables), take(3)
            if mask.bit_count() != 3 or mask in scopes:
                raise ValueError("each encoded scope must be a distinct triple")
            scopes.add(mask)
            names = [i+1 for i in range(self.variables) if mask >> i & 1]
            clauses.extend(exact_one_rows(tuple(-v if center >> j & 1 else v for j,v in enumerate(names))))
        matrix, signs = [], []
        for _ in range(self.measurements):
            matrix.append(take(self.variables+1))
            signs.append(1+take(1))
        offset = take(2)
        if offset == 3:
            raise ValueError("invalid ternary offset")
        return read_source(clauses, self.variables), tuple(matrix), tuple(signs), offset


def report_from_endpoints(rows, read, public_probes, frame, rng, *, rounds=2, shared_budget=0):
    """Read the signed problem from its intact numbered input markers and price the physical mean."""
    if len(public_probes) != frame.bits:
        raise ValueError("one public marker per frame bit is required")
    data = read_endpoint_word(read, public_probes)
    source, matrix, signs, offset = frame.decode(data)
    found, = attained_categories(source, (matrix,), signs, offset, rng, rounds=rounds,
                                 shared_budget=shared_budget)
    category = min(found, default=2)
    width = printer_width(rows, read)
    bounds = digit_intervals(rows, *native_counts(rows, read, width))
    low, high = bounds[category]
    return (low+high)/2, found


def full_domain_categories(clauses, variables, matrices, signs, offset, rng, *, rounds=2, shared_budget=0):
    """Use the matching algorithm on its recognized domain and exact old-word enumeration elsewhere."""
    rows, variables = proper_rows(clauses, variables)
    matrices, signs = checked_queries(variables, matrices, signs, offset)
    try:
        source = read_source(rows, variables)
    except UnsupportedPackets:
        source = None
    if source is not None and len(source.shared) <= shared_budget:
        return attained_categories(source, matrices, signs, offset, rng, rounds=rounds,
                                   shared_budget=shared_budget)
    found = tuple({} for _ in matrices)
    for word in range(1 << variables):
        if all(any(((word >> (abs(lit)-1)) & 1) == (lit > 0) for lit in row) for row in rows):
            for matrix, answer in zip(matrices, found, strict=True):
                answer.setdefault(checksum(word, variables, matrix, signs, offset), word)
    return found


def exact_one_rows(literals):
    return tuple(tuple(-v if corner >> j & 1 else v for j,v in enumerate(literals))
                 for corner in (0,3,5,6,7))


@dataclass(frozen=True)
class GuardedSource:
    original: tuple
    variables: int
    clauses: tuple
    copies: tuple
    helpers: tuple
    guard_copy: int
    width: int

    def queries(self):
        # Equality-cycle helpers vanish on every legal word.
        first = (1 << self.width) | sum(1 << (v-1) for v in self.helpers)
        return ((first,), (first ^ (1 << (self.guard_copy-1)),))

    def decode(self, word):
        return sum(((word >> (self.copies[v][0]-1)) & 1) << (v-1) for v in range(1,self.variables+1))

    def lift(self, original_word=None, *, selections=None):
        """Lift the inactive fallback or a supplied satisfying original assignment."""
        active = original_word is not None
        word = original_word if active else 0
        if not 0 <= word < 1 << self.variables:
            raise ValueError("original word outside the source")
        if selections is not None and (not active or len(selections) != len(self.original)):
            raise ValueError("one chosen true literal per clause is required for an active lift")
        bits = [0] + [(word >> i) & 1 for i in range(self.variables)] + [int(active)]
        bits.extend(int(active)-((word >> i) & 1) for i in range(self.variables))
        for index,row in enumerate(self.original):
            truths = [bits[abs(v)] ^ (v < 0) for v in row]
            if active and 1 not in truths:
                raise ValueError("an active lift needs an original satisfying word")
            selected = truths.index(1) if active else -1
            if selections is not None:
                selected = selections[index]
                if selected not in (0,1,2) or not truths[selected]:
                    raise ValueError("a selected literal must be true")
            picks = [int(j == selected) for j in range(3)]
            bits.extend((*picks, picks[0]+picks[1], *(x-y for x,y in zip(truths,picks,strict=True))))
        return sum(bits[name] << (site-1) for name, sites in enumerate(self.copies) for site in sites)


def guarded_three_contact_source(clauses, variables):
    """An always-feasible signed exact-one source with a known inactive word and at most three contacts."""
    rows, variables = proper_rows(clauses, variables)
    if not rows or {abs(v) for row in rows for v in row} != set(range(1,variables+1)):
        raise ValueError("use a nonempty formula with consecutive used names")
    guard = variables+1
    logical = [(v, -guard, guard+v) for v in range(1,variables+1)]
    fresh = guard+variables+1
    for row in rows:
        a,b,c,partial = range(fresh,fresh+4)
        logical.extend(((a,b,-partial),(partial,c,-guard)))
        logical.extend((pick,-lit,fresh+4+j) for j,(pick,lit) in enumerate(zip((a,b,c),row,strict=True)))
        fresh += 7
    copies = [[] for _ in range(fresh)]
    scopes = []
    site = 0
    for row in logical:
        local = []
        for v in row:
            site += 1
            copies[abs(v)].append(site)
            local.append(site if v > 0 else -site)
        scopes.append(tuple(local))
    helpers = []
    for group in copies:
        if len(group) > 1:
            for a,b in zip(group, group[1:]+group[:1], strict=True):
                site += 1
                scopes.append((a,-b,site))
                helpers.append(site)
    printed = tuple(row for scope in scopes for row in exact_one_rows(scope))
    return GuardedSource(rows, variables, printed, tuple(map(tuple,copies)), tuple(helpers),
                         copies[guard][0], site)


def padded_three_contact_source(clauses, variables, blocks):
    if type(blocks) is not int or blocks < 0:
        raise ValueError("a nonnegative pad size is required")
    rows, variables = proper_rows(clauses, variables)
    pads = tuple(tuple(variables+3*i+j for j in (1,2,3)) for i in range(blocks))
    return guarded_three_contact_source(rows+pads, variables+3*blocks)
