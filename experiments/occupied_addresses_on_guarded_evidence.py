"""Sample the balanced guarded expander references using occupied-address queries."""

from dataclasses import dataclass
from fractions import Fraction as F
from itertools import product
from random import Random

from affine_path_uniform_filter import guarded
from random_column_bases_on_affine_sat import coordinate_forms
from reading_one_affine_path_syndrome import evidence, loss, syndrome_word, truth
from sampler_local_views import mgg_edges


@dataclass(frozen=True)
class Layout:
    n: int
    edges: int
    yes: bool
    switch: int
    old: tuple
    guards: tuple
    markers: tuple
    bulk: tuple


def make_layout(n, edges, yes):
    old = []
    for j, (v, w) in enumerate(edges, 1):
        assert 1 <= v <= n and 1 <= w <= n and v != w
        for sa, sb, sc in product(((1,) if yes else (1, -1)), (1, -1), (1, -1)):
            old.extend([(sa*(n+j), sb*v, sc*w)] * (8 if yes else 4))
    switch = n + len(edges) + 1
    guards = guarded(old, switch-1, len(edges))
    singletons = [[] for _ in range(switch+len(old)+1)]
    forms = []
    for address, (mask, offset) in enumerate(coordinate_forms(guards)):
        variables = []
        while mask:
            bit = mask & -mask
            variables.append(bit.bit_length())
            mask ^= bit
        if len(variables) == 1 and len(singletons[variables[0]]) < 2:
            singletons[variables[0]].append((address, offset))
        else:
            forms.append((address, tuple(variables), offset))
    assert all(len(pair) == 2 for pair in singletons[1:])
    return Layout(n, len(edges), yes, switch, tuple(old), tuple(guards),
                  tuple(tuple(pair) for pair in singletons), tuple(forms))


def edge_weights(u, yes):
    options = []
    for y in (0, 1):
        local = []
        for a in (0, 1):
            first = u**(y*(1-a))
            local.append((first+u)*(first+1)**3)
        private = tuple(v**8 for v in local) if yes else ((local[0]*local[1])**4,)*2
        options.append((private, u**(1-y) * sum(private)))
    return options


def coin(rng, one, zero):
    probability = one/(one+zero)
    return int(rng.randrange(probability.denominator) < probability.numerator)


def switch_draw(rng, edges, constants):
    """An absorbing nearest-neighbor walk with a fixed rational step coin."""
    pos = 0
    while abs(pos) != edges:
        pos += 2*coin(rng, constants[1][1], constants[0][1])-1
    return int(pos > 0)


def sample(plan, odds, rng, emit, occupied):
    """All lists in plan are read-only input. emit and occupied are the sink API."""
    u = odds**4
    constants = edge_weights(u, plan.yes)

    def store_bit(variable, value):
        address, offset = plan.markers[variable][value]
        emit(address, offset ^ value)

    def read(variable):
        return int(occupied(plan.markers[variable][1][0]))

    y = switch_draw(rng, plan.edges, constants)
    store_bit(plan.switch, y)
    for vertex in range(1, plan.n+1):
        store_bit(vertex, rng.randrange(2))
    zero, one = constants[y][0]
    for j in range(plan.edges):
        store_bit(plan.n+j+1, coin(rng, one, zero))
    for j, clause in enumerate(plan.old, 1):
        a, b, c = (read(abs(lit)) ^ (lit < 0) for lit in clause)
        helper = coin(rng, u**((1-b)*(1-c)), u**(y*(1-a)))
        store_bit(plan.switch+j, helper)
    for address, variables, offset in plan.bulk:
        value = offset
        for v in variables:
            value ^= read(v)
        emit(address, value)
    for v in range(1, len(plan.markers)):
        value = read(v)
        address, offset = plan.markers[v][1-value]
        emit(address, offset ^ value)


class RecordingSink:
    """The checker owns this array. The emitter only receives its two methods."""

    def __init__(self, size):
        self.output = [None]*size
        self.queries = 0

    def emit(self, address, value):
        assert self.output[address] is None and value in (0, 1)
        self.output[address] = value

    def occupied(self, address):
        self.queries += 1
        return self.output[address] is not None


def literal_weights(odds):
    def triple(values):
        pattern = sum(b << j for j, b in enumerate(values))
        weight = sum(1 ^ ((subset & pattern).bit_count() % 2) for subset in range(1, 8))
        return odds**(weight-3)

    return {(y, a, b, c): tuple(triple((1-y, a, helper)) * triple((1-helper, b, c))
                                for helper in (0, 1))
            for y, a, b, c in product(range(2), repeat=4)}


def verify_old_weights(plan, odds):
    u = odds**4
    literal = literal_weights(odds)
    constants = edge_weights(u, plan.yes)
    totals = [F(0), F(0)]
    controls = 0
    for word in range(1 << (plan.switch-1)):
        for y in (0, 1):
            actual = u**(plan.edges*(1-y))
            for clause in plan.old:
                key = (y, *(truth(lit, word) for lit in clause))
                actual *= sum(literal[key])
            expected = u**(plan.edges*(1-y))
            for j in range(plan.edges):
                expected *= constants[y][0][word >> (plan.n+j) & 1]
            assert expected == actual
            totals[y] += actual
            controls += 1
    assert totals == [2**plan.n * c**plan.edges for _, c in constants]
    return controls


def verify_samples(plan, odds, rng, trials):
    u = odds**4
    rows = evidence(plan.guards)
    literal = literal_weights(odds)
    constants = edge_weights(u, plan.yes)
    totals = [2**plan.n * c**plan.edges for _, c in constants]
    total_queries = addresses = 0
    for _ in range(trials):
        k = 7*len(plan.guards)
        sink = RecordingSink(k)
        sample(plan, odds, rng, sink.emit, sink.occupied)
        assert None not in sink.output
        code = sum(bit << i for i, bit in enumerate(sink.output))
        word = sum((sink.output[address] ^ offset) << (v-1)
                   for v in range(1, len(plan.markers))
                   for address, offset in plan.markers[v][:1])
        assert syndrome_word(plan.guards, word) == code
        assert all((mask & code).bit_count() % 2 == rhs for mask, rhs in rows)
        y = truth(plan.switch, word)
        probability = totals[y]/(sum(totals)*2**plan.n)
        for j in range(plan.edges):
            private = constants[y][0]
            probability *= private[word >> (plan.n+j) & 1]/sum(private)
        for j, clause in enumerate(plan.old, 1):
            key = (y, *(truth(lit, word) for lit in clause))
            local = literal[key]
            probability *= local[truth(plan.switch+j, word)]/sum(local)
        assert probability * sum(totals) == u**loss(plan.guards, word)
        assert sink.queries <= 4*k
        addresses += k
        total_queries += sink.queries
    return addresses, total_queries


def walk_controls():
    checks = 0
    for e in range(1, 11):
        for p in (F(1, 2), F(1, 7), F(2, 3), F(9, 10)):
            # Solve both absorbing recurrences by propagating affine functions
            # of the value at position 1, then fixing the boundary at 2e.
            values = []
            for terminal, increment in ((1, 0), (0, 1)):
                slope, intercept = [F(0), F(1)], [F(0), F(0)]
                for j in range(1, 2*e):
                    slope.append((slope[j]-(1-p)*slope[j-1])/p)
                    intercept.append((intercept[j]-(1-p)*intercept[j-1]-increment)/p)
                values.append(slope[e]*(terminal-intercept[-1])/slope[-1]+intercept[e])
            hit, work = values
            assert hit == p**e/(p**e+(1-p)**e)
            assert work == (e*e if p == F(1, 2) else e*(2*hit-1)/(2*p-1))
            assert 0 < work <= e*e
            checks += 1
    return checks


if __name__ == "__main__":
    rng = Random(7813)
    totals = [0, 0, 0]
    for n, edges in ((2, [(1, 2)]), (2, [(1, 2), (1, 2)]),
                     (3, [(1, 2), (1, 3)]), (3, [(1, 2), (2, 3), (3, 1)])):
        for yes, odds in product((False, True), (F(1), F(2, 3), F(1, 4))):
            layout = make_layout(n, edges, yes)
            result = (verify_old_weights(layout, odds), *verify_samples(layout, odds, rng, 7))
            totals = [a+b for a, b in zip(totals, result)]
    print("Exact old records, emitted coordinates, occupied-address reads:", *totals)
    print("Exact switch-walk probabilities and expected work:", walk_controls())
    edges = [(v+1, w+1) for v, w in mgg_edges(4)]
    for yes in (True, False):
        layout = make_layout(16, edges, yes)
        print("Four-by-four expander, YES" if yes else "Four-by-four expander, NO",
              *verify_samples(layout, F(1, 4), rng, 1))
