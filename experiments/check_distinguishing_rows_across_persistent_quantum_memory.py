"""Exact finite distinguishing-address reader and retained-phase circuit controls.

The finite reader enumerates each small bank's masks. Its suffix list and
real reads are computed from the transitions, without a list of influential
cells. Probabilities use integer weights with a common scale at each cut.
"""

from dataclasses import dataclass
from fractions import Fraction
from functools import cache
from itertools import product
from math import prod

from check_sparse_coherent_reader_for_robust_terminal_oracles import exact_masses, walsh
from sparse_coherent_reader_for_robust_terminal_oracles import Layer, terminal_read


def bit(word, site):
    return (word >> site) & 1


def decision(accepted, total):
    if 3 * accepted <= total:
        return 0
    if 3 * accepted >= 2 * total:
        return 1
    raise ValueError("middle acceptance on this reachable combination")


@dataclass(frozen=True)
class Block:
    sites: int
    scale: int
    # Each table supplies one weighted list of destinations per incoming state.
    transitions: tuple

    def pull(self, word, effect):
        return tuple(sum(weight * effect[target] for target, weight in moves)
                     for moves in self.transitions[word])

    def advance(self, word, state):
        following = [0] * len(state)
        for mass, moves in zip(state, self.transitions[word]):
            for target, weight in moves:
                following[target] += mass * weight
        assert sum(following) == self.scale * sum(state)
        return tuple(following)


def table_block(sites, dimension, scale, moves):
    transitions = []
    for word in range(1 << sites):
        rows = tuple(tuple(moves(word, s)) for s in range(dimension))
        assert all(sum(w for _, w in row) == scale for row in rows)
        transitions.append(rows)
    return Block(sites, scale, tuple(transitions))


@dataclass(frozen=True)
class Representative:
    rows: tuple
    effect: tuple


class FiniteReader:
    def __init__(self, blocks, final, pools=None):
        self.blocks = blocks
        self.final = final
        self.scales = [prod(b.scale for b in blocks[i:]) for i in range(len(blocks)+1)]
        pools = pools or [range(1 << b.sites) for b in blocks]
        self.suffixes = [[] for _ in self.scales]
        self.suffixes[-1] = [Representative((), final)]
        self.merges = self.unequal_merges = self.candidates = 0
        for i in reversed(range(len(blocks))):
            keep = self.suffixes[i]
            for word, tail in product(pools[i], self.suffixes[i+1]):
                effect = blocks[i].pull(word, tail.effect)
                self.candidates += 1
                for other in keep:
                    distance = max(abs(a-b) for a, b in zip(effect, other.effect))
                    if 6 * distance <= self.scales[i]:
                        self.merges += 1
                        self.unequal_merges += int(distance != 0)
                        break
                else:
                    keep.append(Representative((word,) + tail.rows, effect))

    @cache
    def relevant(self, i, state):
        block = self.blocks[i]
        signatures = []
        total = sum(state) * self.scales[i]
        for word in range(1 << block.sites):
            following = block.advance(word, state)
            outcomes = []
            for rep in self.suffixes[i+1]:
                numerator = sum(p*e for p, e in zip(following, rep.effect))
                outcomes.append(decision(numerator, total))
            signatures.append(tuple(outcomes))

        names, groups = [], 0

        def visit(lo, hi):
            nonlocal groups
            groups += 1
            mask = ((1 << (hi-lo)) - 1) << lo
            if all(bits == signatures[word & ~mask] for word, bits in enumerate(signatures)):
                return
            if hi-lo == 1:
                names.append(lo)
            else:
                middle = (lo+hi)//2
                visit(lo, middle)
                visit(middle, hi)

        visit(0, block.sites)
        return tuple(names), groups

    def read(self, lookup):
        state = (1,) + (0,) * (len(self.final)-1)
        names, sparse = [], []
        for i, block in enumerate(self.blocks):
            current, _ = self.relevant(i, state)
            word = 0
            for site in current:
                names.append((i, site))
                word |= lookup(i, site) << site
            sparse.append(word)
            state = block.advance(word, state)
        numerator = sum(p*e for p, e in zip(state, self.final))
        return decision(numerator, sum(state)), tuple(names), tuple(sparse)


def swap_phases(s):
    return ((s & 1) << 1) | (s >> 1)


def selected(mode, state):
    a, b = bit(state, 0), bit(state, 1)
    return (a, b, a ^ b, 1-a)[mode]


def phase_blocks(extra_noise=True):
    def first(word, s):
        target = s ^ bit(word, 1) ^ (bit(word, 3) << 1)
        hits = word.bit_count()
        return ((target, 64-hits), (target ^ 1, hits))

    def switched(word, s):
        target = swap_phases(s) if bit(word, 0) else s
        target ^= bit(word, 2)
        hits = word.bit_count() if extra_noise else 0
        return ((target, 128-hits), (target ^ 1, hits))

    def measure(word, s):
        mode = bit(word, 0) + 2*bit(word, 3)
        return ((selected(mode, s), 1),)

    def terminal(word, s):
        return ((bit(word, s & 1), 1),)

    return (table_block(4, 4, 64, first), table_block(4, 4, 128, switched),
            table_block(4, 4, 1, measure), table_block(2, 4, 1, terminal))


def literal_probabilities(words, extra_noise=True):
    u, v, w, terminal = words
    counts = [0, 0]
    # Separate the regular coin outcomes from the actual addressed records.
    flags_u = (0,)*60 + tuple(bit(u, z) for z in range(4))
    flags_v = ((0,)*124 + tuple(bit(v, z) for z in range(4))
               if extra_noise else (0,)*128)
    for toggle_u, toggle_v in product(range(2), repeat=2):
        a, b = bit(u, 1) ^ toggle_u, bit(u, 3)
        if v & 1:
            a, b = b, a
        a ^= bit(v, 2) ^ toggle_v
        value = (a, b, a ^ b, 1-a)[(w & 1) + 2*bit(w, 3)]
        counts[bit(terminal, value)] += flags_u.count(toggle_u) * flags_v.count(toggle_v)
    assert sum(counts) == 8192
    return tuple(counts)


def all_phase_tables():
    reader = FiniteReader(phase_blocks(), (0, 1, 0, 1))
    assert reader.relevant(0, (1, 0, 0, 0))[0] == (1, 3)
    assert reader.unequal_merges > 0
    tables = different_laws = total_reads = 0
    distinct_traces = set()
    physical_values = {}
    for u, v, w in product(range(16), repeat=3):
        for term in range(4):
            words = (u, v, w, term)
            queried = []

            def lookup(i, site):
                queried.append((i, site))
                return bit(words[i], site)

            answer, names, sparse = reader.read(lookup)
            assert tuple(queried) == names and len(names) == len(set(names))
            physical = literal_probabilities(words)
            if sparse not in physical_values:
                physical_values[sparse] = literal_probabilities(sparse)
            other = physical_values[sparse]
            assert answer == decision(physical[1], sum(physical)) == decision(other[1], sum(other))
            assert len(names) <= 7
            different_laws += int(other != physical)
            tables += 1
            total_reads += len(names)
            distinct_traces.add(names)
    assert different_laws and len(distinct_traces) >= 4
    # Both tours emit the same label until the future measurement.
    assert literal_probabilities((0, 0, 1, 2))[1] == 0
    assert literal_probabilities((8, 0, 1, 2))[1] == 8192
    assert decision(literal_probabilities((0, 0, 0, 2))[1], 8192) == 0
    assert decision(literal_probabilities((8, 0, 0, 2))[1], 8192) == 0
    # An unnamed site changes a true marginal at the same named answers.
    assert literal_probabilities((0, 0, 0, 2)) != literal_probabilities((1, 0, 0, 2))
    return (tables, total_reads, len(distinct_traces), different_laws,
            [len(reps) for reps in reader.suffixes], reader.candidates, reader.unequal_merges)


def tomography():
    reader = FiniteReader(phase_blocks(), (0, 1, 0, 1))
    checks = complex_effects = 0
    for i, reps in enumerate(reader.suffixes):
        for rep, chart in product(reps, range(4)):
            # A diagonal effect in an X/Y product basis. All four columns of
            # this basis have entries in {1,-1,i,-i}/2, hence exact dyadics.
            unitary = [[(1j)**((j & chart).bit_count()) * (-1)**((j & s).bit_count())/2
                        for s in range(4)] for j in range(4)]
            matrix = [[sum(unitary[j][s]*unitary[k][s].conjugate()*rep.effect[s]
                           for s in range(4))/reader.scales[i] for k in range(4)]
                      for j in range(4)]

            def measure(probe):
                length = sum(abs(v)**2 for v in probe)
                return sum(probe[j].conjugate()*matrix[j][k]*probe[k]
                           for j, k in product(range(4), repeat=2)).real/length

            diag = [measure(tuple(int(k == j) for k in range(4))) for j in range(4)]
            for j in range(4):
                assert diag[j] == matrix[j][j]
                checks += 1
                for k in range(j+1, 4):
                    half = (diag[j]+diag[k])/2
                    real = measure(tuple(int(a == j or a == k) for a in range(4))) - half
                    imag = half - measure(tuple(int(a == j) + 1j*int(a == k) for a in range(4)))
                    assert complex(real, imag) == matrix[j][k]
                    checks += 2
                    complex_effects += int(imag != 0)
    assert complex_effects
    return checks, complex_effects


def rare_suffixes():
    checks = 0
    for d in range(1, 8):
        mask = (1 << d)-1
        oriented = [v for v in range(1 << (2*d))
                    if (v & mask) == mask and (v >> d) == mask]
        assert len(oriented) == 1
        # The uniform odd-parity mask is (2d-1)-wise independent but
        # never preserves both prescribed outcomes of the two indicators.
        assert oriented[0].bit_count() % 2 == 0
        for missing in range(2*d):
            odd = [v & ~(1 << missing) for v in range(1 << (2*d)) if v.bit_count() % 2]
            assert len(odd) == len(set(odd)) == 1 << (2*d-1)
            checks += len(odd)
    # One random whole suffix distinguishes the first bit with chance 2^-80.
    first = table_block(1, 2, 1, lambda word, s: ((word, 1),))
    later = table_block(1, 2, 1, lambda word, s: ((s & word, 1),))
    chain = FiniteReader((first,) + (later,)*80, (0, 1))
    assert chain.relevant(0, (1, 0))[0] == (0,)
    assert any(rep.rows == (1,)*80 for rep in chain.suffixes[1])
    assert max(map(len, chain.suffixes)) == 2
    truth, trace, _ = chain.read(lambda i, site: int(i != 55))
    assert truth == 0 and trace == tuple((i, 0) for i in range(56))
    return checks, chain.candidates, len(trace)


def coherent_layers(width):
    # Coordinates are z, four coin bits, two memory bits and a fresh label.
    # Unused private junk in this purification never enters a later block.
    sites = 1 << width
    offset = width + 4

    def write_phases(state, route):
        m = (state >> offset) & 3
        u = route(1) + 2*route(sites-1)
        if ((state >> width) & 15) == 0:
            u ^= route(state & (sites-1))
        return ((state, (-1)**((u & m).bit_count())),)

    def switch(state, route):
        m = (state >> offset) & 3
        if route(sites):
            following = swap_phases(m)
            state ^= (m ^ following) << offset
            m = following
        sign = (-1)**((m & 1)*route(sites+2))
        return ((state, sign),)

    def observe(state, route):
        mode = route(2*sites) + 2*route(2*sites+3)
        label = selected(mode, (state >> offset) & 3)
        return ((state ^ (label << (offset+2)), 1),)

    gates = (walsh(width+6), Layer(1, write_phases), Layer(1, switch),
             walsh(2, offset), Layer(1, observe))
    return gates, lambda state: bit(state, offset+2)


def named_phase_read(width, route, data):
    size = 1 << width
    a, b = route(1), route(size-1)
    if route(size):
        a, b = b, a
    a ^= route(size+2)
    mode = route(2*size) + 2*route(2*size+3)
    return data(selected(mode, a+2*b))


def gate_controls():
    gates, address_of = coherent_layers(2)
    cases = 0
    for u in range(16):
        for v in (0, 1, 4, 5):
            for w in (0, 1, 8, 9):
                words = u, v, w
                read = lambda site: bit(words[site//4], site % 4)
                physical = exact_masses(gates, address_of, read)
                counts = literal_probabilities((*words, 2), extra_noise=False)
                assert physical.get(1, 0) == Fraction(counts[1], sum(counts))
                assert named_phase_read(2, read, lambda y: y) == decision(counts[1], sum(counts))
                cases += 1
    # Same class, large z. The regular record has first phase one. Every z
    # has a private continuation to that heavy terminal. The small claimed
    # cone bound is false and the previously published reader drops it all.
    width = 12
    gates, address_of = coherent_layers(width)
    route = lambda site: int(site == 1)
    end = lambda address: address
    clipped = terminal_read(gates, address_of, route, end, 1)
    assert clipped.method == "default" and clipped.bit == 0 and clipped.routing_reads == 0
    assert clipped.clipped_coordinates == 1 << (width+6)
    actual = 1 - Fraction(1, 16 << width)
    assert actual > Fraction(2, 3) and named_phase_read(width, route, end) == 1
    calls, ends = [], []
    def wide(site):
        calls.append(site)
        return int(site == 1)
    def finish(label):
        ends.append(label)
        return label
    assert named_phase_read(96, wide, finish) == 1
    assert len(set(calls)) == 6 and max(calls).bit_length() == 98 and ends == [1]
    return cases, clipped.clipped_coordinates, actual, calls, ends


def address_register():
    # Earlier one-bit rows spell the binary address in D orthogonal states.
    # All 2^D terminal tables give distinguishable effects, with one read
    # per earlier row and one final read required by the explicit algorithm.
    checked = 0
    for width in range(1, 5):
        dimension = 1 << width
        effects = {sum(bit(word, s) << s for s in range(dimension))
                   for word in range(1 << dimension)}
        assert len(effects) == 1 << dimension
        for s in range(dimension):
            reached = 0
            for j in reversed(range(width)):
                reached = 2*reached + bit(s, j)
            assert reached == s
        checked += len(effects)
    return checked


if __name__ == "__main__":
    print("full phase decisions, named reads, traces, different sparse laws, representatives, candidates, nonidentical merges",
          all_phase_tables())
    print("exact tomography components and nonzero imaginary components", tomography())
    print("limited-independence checks, rare-suffix candidates and actual short-circuit reads", rare_suffixes())
    print("full coherent laws, discarded configurations, heavy mass and wide ordinary addresses", gate_controls())
    print("distinguishable suffix effects on growing address registers", address_register())
