"""Glue a marked planar clause histogram to a commuting two-state private cycle."""

from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import product
from random import SystemRandom

from perfect_fano_winding import exact_choice
from planar_cold_clause_partition import COLD, PlanarClauseLoss, draw_tree_word


BITS = (0, 1)
IDENTITY = (1, 0, 0, 1)


def loss(rows, word):
    return sum(all(word[abs(v)] == (v < 0) for v in row) for row in rows)


def matrix_product(a, b):
    return tuple(a[2*i]*b[j]+a[2*i+1]*b[2+j] for i in BITS for j in BITS)


def matrix_power(a, n):
    value = IDENTITY
    while n:
        if n % 2:
            value = matrix_product(value, a)
        n //= 2
        if n:
            a = matrix_product(a, a)
    return value


def classify_trace_order(matrices):
    """Return pairwise commutativity and a shortest witness to a change in trace order."""
    first = None
    letters = enumerate(matrices)
    for i, (a, b, c, d) in letters:
        direction = (a - d, b, c)
        if not any(direction):
            continue
        if first is None:
            first, first_vector = i, direction
            continue
        x, y, z = first_vector
        u, v, w = direction
        normal = (y * w - z * v, z * u - x * w, x * v - y * u)
        if any(normal):
            second = i
            break
    else:
        # All matrices lie in the span of the identity and a single generator.
        return True, None

    # Earlier letters lie in the plane by construction.
    # For K = [A_first, A_second], tr(C K) is the dot product below.
    x, y, z = normal
    for i, (a, b, c, d) in letters:
        if (a - d) * x + b * y + c * z:
            return False, ((i,), first, second)

    # Now all generators preserve ker(K) if det(K) = -x² - yz vanishes.
    # Otherwise tr(A_first A_second K) = -det(K) certifies a two-letter context.
    if x * x + y * z:
        return False, ((first, second), first, second)
    return False, None


def trace_order_witness(matrices):
    """Return a shortest context and swapped-letter indices, or None for order independence."""
    return classify_trace_order(matrices)[1]


def polynomial_counts(encoded, digit):
    mask = (1 << digit)-1
    degree = 0
    while encoded:
        coefficient = encoded & mask
        if coefficient:
            yield degree, coefficient
        encoded >>= digit
        degree += 1


def scalar_mass(counts, eta, cutoff):
    return sum((n*eta**d for d, n in counts if cutoff is None or d <= cutoff), F(0))


def edge_count_histogram(core, groups, pins=None):
    """Return full core word counts by original loss and signed difference counts per group."""
    pins = dict(pins or {})
    if any(i not in range(len(core.edges)) or b not in BITS for i, b in pins.items()):
        raise ValueError("invalid retained edge-difference pin")
    if core.omitted_bound:
        raise ValueError("the marked core must retain its complete original loss")
    fields = list(core.fields)
    stride = core.max_degree+1
    for group in groups:
        for edge, marked_value in group:
            pair = list(fields[edge])
            pair[marked_value] <<= core.digit*stride
            fields[edge] = tuple(pair)
        stride *= len(group)+1
    if core.joins is not None:
        packed = core.joins.mass(fields, pins)
    elif fields:
        packed = fields[0][pins[0]] if pins else sum(fields[0])
    else:
        packed = 1
    packed = F(packed)
    if packed.denominator != 1 or packed < 0:
        raise ArithmeticError("a positive marked planar count must be an integer")
    result = {}
    for index, multiplicity in polynomial_counts(packed.numerator, core.digit):
        index, degree = divmod(index, core.max_degree+1)
        counts = []
        for group in groups:
            index, count = divmod(index, len(group)+1)
            counts.append(count)
        cost, remainder = divmod(core.ceiling-core.unit*degree, 8)
        if index or remainder or not 0 <= cost <= core.clause_count:
            raise ArithmeticError("marked digit is outside the native loss and count ranges")
        result[cost, tuple(counts)] = multiplicity*core.lifts
    return result


@dataclass(frozen=True)
class CyclePacket:
    edge: tuple
    left: int
    right: int
    helpers: tuple
    rows: tuple


class LocalTransfer:
    def __init__(self, packet, digit):
        self.packet = packet
        self.helper_words = tuple(product(BITS, repeat=len(packet.helpers)))
        self.costs = {}
        matrices = {}
        for a, b in product(BITS, repeat=2):
            matrix = []
            for left, right in product(BITS, repeat=2):
                word = dict(zip(packet.edge, (a, b))) | {packet.left: left, packet.right: right}
                costs = [loss(packet.rows, word | dict(zip(packet.helpers, z))) for z in self.helper_words]
                self.costs[a, b, left, right] = costs
                matrix.append(sum(1 << (digit*d) for d in costs))
            matrices[a, b] = tuple(matrix)
        if matrices[0, 0] != matrices[1, 1] or matrices[0, 1] != matrices[1, 0]:
            raise ValueError("the summed literal transfer reads more than its retained edge difference")
        self.matrices = matrices[0, 0], matrices[0, 1]


class CountedClauseCycle:
    """A supplied literal decomposition is checked before any type-count compression."""

    def __init__(self, core_rows, packets, core_variables=None):
        self.core_rows = tuple(core_rows)
        packets = tuple(packets)
        self.core = PlanarClauseLoss(self.core_rows, core_variables)
        self.clauses = self.core_rows+tuple(row for p in packets for row in p.rows)
        if any(len(row) != 3 or len(set(map(abs, row))) != 3 or
               any(type(v) is not int or not v for v in row) for row in self.clauses):
            raise ValueError("use proper ternary clauses on three distinct original sites")
        if len(packets) < 3 or any(p.right != packets[(i+1)%len(packets)].left for i, p in enumerate(packets)):
            raise ValueError("the supplied private state sites must form a cycle")
        private = [p.left for p in packets]+[v for p in packets for v in p.helpers]
        if (len(private) != len(set(private)) or set(private).intersection(self.core.variables)
                or any(type(v) is not int or v <= 0 for v in private)):
            raise ValueError("private cycle and local helper sites must be distinct from core sites")
        edges = {edge: j for j, edge in enumerate(self.core.edges)}
        marked = [tuple(sorted(p.edge)) for p in packets]
        if len(set(marked)) != len(marked) or any(e not in self.core.terms or e not in edges for e in marked):
            raise ValueError("each cycle packet must mark a distinct retained core pair")
        self.digit = max(len(private)+1, 4*(max(len(p.helpers) for p in packets)+1)+1)
        self.transfers, self.groups, self.types = [], [], []
        types = {}
        for p, e in zip(packets, marked):
            allowed = {*p.edge, p.left, p.right, *p.helpers}
            if any(abs(v) not in allowed for row in p.rows for v in row):
                raise ValueError("private packet touches a site outside its supplied terminals and helpers")
            transfer = LocalTransfer(p, self.digit)
            self.transfers.append(transfer)
            pair = tuple(sorted(transfer.matrices))
            if pair not in types:
                types[pair] = len(self.types)
                self.types.append(pair)
                self.groups.append([])
            # The larger matrix in this canonical ordering defines the counted orientation.
            marked_value = int(transfer.matrices == pair)
            self.groups[types[pair]].append((edges[e], marked_value))
        matrices = sorted({a for pair in self.types for a in pair})
        self.commuting, self.trace_witness = classify_trace_order(matrices)
        self.private_counts = {}

    def residual_histogram(self, counts):
        if self.trace_witness is not None:
            raise ValueError("the literal trace depends on cyclic order")
        if len(counts) != len(self.groups) or any(c not in range(len(g)+1) for c, g in zip(counts, self.groups)):
            raise ValueError("edge count outside its type range")
        counts = tuple(counts)
        if counts not in self.private_counts:
            matrix = IDENTITY
            for (a, b), group, c in zip(self.types, self.groups, counts):
                matrix = matrix_product(matrix, matrix_power(a, len(group)-c))
                matrix = matrix_product(matrix, matrix_power(b, c))
            self.private_counts[counts] = dict(polynomial_counts(matrix[0]+matrix[3], self.digit))
        return self.private_counts[counts]

    def histogram(self, pins=None):
        if self.trace_witness is not None:
            raise ValueError("the literal trace depends on cyclic order")
        result = Counter()
        for (a, counts), core_n in edge_count_histogram(self.core, self.groups, pins).items():
            for b, private_n in self.residual_histogram(counts).items():
                result[a+b] += core_n*private_n
        return dict(result)

    def partition(self, eta=COLD, *, max_loss=None, pins=None):
        eta = F(eta)
        if eta < 0:
            raise ValueError("clause activity must be nonnegative")
        return scalar_mass(self.histogram(pins).items(), eta, max_loss)

    def suffixes(self, core_word):
        suffix = [IDENTITY]
        for f in reversed(self.transfers):
            a, b = (core_word[v] for v in f.packet.edge)
            suffix.append(matrix_product(f.matrices[a ^ b], suffix[-1]))
        return list(reversed(suffix))

    def at_private_rank(self, core_word, level, index, suffix=None):
        """Decode one index among the named private words at exactly this native loss."""
        if type(level) is not int or level < 0 or type(index) is not int or index < 0:
            raise ValueError("a loss and a zero-based private rank must be nonnegative integers")
        suffix = self.suffixes(core_word) if suffix is None else suffix
        mask = (1 << self.digit)-1
        def coefficient(packed, degree):
            return (packed >> (degree*self.digit)) & mask if degree >= 0 else 0
        def pick(options):
            nonlocal index
            for option, count in options:
                if index < count:
                    return option
                index -= count
            raise ValueError("the private rank exceeds the selected loss fiber")
        root = state = pick((s, coefficient(suffix[0][3*s], level)) for s in BITS)
        word = dict(core_word)
        for i, f in enumerate(self.transfers):
            p = f.packet
            a, b = (word[v] for v in p.edge)
            options = []
            for new in BITS:
                for z, d in zip(f.helper_words, f.costs[a, b, state, new]):
                    count = coefficient(suffix[i+1][2*new+root], level-d)
                    options.append(((new, z, d), count))
            word[p.left] = state
            state, z, spent = pick(options)
            word.update(zip(p.helpers, z))
            level -= spent
        assert state == root and level == index == 0
        return word

    def complete(self, core_word, eta, max_loss, rng):
        """Choose the exact private loss and index, then restore the supplied ordered boundary."""
        eta = F(eta)
        if eta < 0:
            raise ValueError("clause activity must be nonnegative")
        suffix = self.suffixes(core_word)
        trace = suffix[0][0]+suffix[0][3]
        cap = None if max_loss is None else max_loss-loss(self.core_rows, core_word)
        sizes = {d: count for d, count in polynomial_counts(trace, self.digit) if cap is None or d <= cap}
        weights = [n*eta**d for d, n in sizes.items()]
        if not sum(weights):
            raise ValueError("the requested private support is empty")
        level = exact_choice(tuple(sizes), weights, rng)
        return self.at_private_rank(core_word, level, rng.randrange(sizes[level]), suffix)

    def draw(self, eta=COLD, rng=None, *, max_loss=None, pins=None):
        rng = SystemRandom() if rng is None else rng
        core = draw_tree_word(self.core.tree, self.core.free, self.core.fixed,
                              lambda p: self.partition(eta, max_loss=max_loss, pins=p), rng, pins)
        return self.complete(core, eta, max_loss, rng)
