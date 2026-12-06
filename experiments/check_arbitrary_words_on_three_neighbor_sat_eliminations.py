"""Decode independent-square proper words and check their actual signed-clause costs."""

from collections import Counter, defaultdict
from itertools import permutations, product

import numpy as np

from arbitrary_ternary_clauses_on_independent_square_endpoints import independent_squares
from check_balanced_endpoint_slopes_on_numbered_sat import marks_from_slopes
from check_propagated_horn_words_on_numbered_sat_squares import old_source
from check_signed_cocircuit_extensions_on_numbered_sat import signed_program


def square_cost(x, y, p, q, private):
    return (0, x ^ p, y ^ q, x ^ y ^ p ^ q).count(private)


def selector_geometry():
    total = 0
    for signs, bits in product(product(range(2), repeat=3), repeat=2):
        terms = [(d*v, d*s, p) for d, v, s, p in zip((1, 2, 3), bits, signs, (0, 0, 1))]
        costs = [[] for _ in range(4)]
        for center in range(4):
            for private in product(range(4), repeat=3):
                costs[center].append(sum(square_cost(center, x, p, q, t)
                                         for (x, q, p), t in zip(terms, private)))
                total += 1
        working = [i for i, c in enumerate(costs) if min(c) == 0]
        truths = tuple(a == b for a, b in zip(signs, bits))
        assert bool(working) == any(truths)
        assert min(map(min, costs)) == int(not any(truths))
        if truths == (True, False, False):
            assert working == [2]
    return total


def arbitrary_private_squares():
    # Bit-slice all seventeen independently set physical bits of a signed
    # square. Keep exact costs zero through four, sufficient at every root.
    n = 17
    all_bits = (1 << (1 << n))-1
    columns = [0]
    for i in range(n):
        width = 1 << i
        columns.append((all_bits // ((1 << (2*width))-1)) * (((1 << width)-1) << width))
    by_cost = Counter()
    for p, q in product(range(4), repeat=2):
        edges, marks = marks_from_slopes(2, [(0, 1, p, q)])
        program = signed_program(2, edges, marks, 197)
        assert program.n == n and len(program.body) == 48
        layers = [all_bits, 0, 0, 0, 0]
        for row in program.body:
            bad = all_bits
            for v in row:
                bad &= (all_bits ^ columns[v]) if v > 0 else columns[-v]
            layers = [(s & ~bad) | (layers[i-1] & bad if i else 0) for i, s in enumerate(layers)]
        for x, y, private in product(range(4), repeat=3):
            pattern = all_bits
            for i in range(6):
                bit = ((x | (y << 2) | (private << 4)) >> i) & 1
                pattern &= (all_bits ^ columns[i+1]) if bit else columns[i+1]
            assert pattern.bit_count() == 1 << 11
            minimum = next(i for i,s in enumerate(layers) if s & pattern)
            coherent = square_cost(x, y, p, q, private)
            assert minimum <= coherent and (minimum == 0) == (coherent == 0)
            by_cost[coherent, minimum] += 1
    print("arbitrary private square assignments, signed root minima", 16*(1 << n), sorted(by_cost.items()), flush=True)


def signed_source(contradictory):
    # To satisfy a failed central clause through a or b, pay at least one
    # of that terminal's private four clauses, even with freely chosen pads.
    rows = [(1 if i < 2 or not contradictory else -1, 2+2*i, 3+2*i) for i in range(4)]
    for a in range(2, 10):
        h = 10+2*(a-2)
        rows.extend((-a, s*h, t*(h+1)) for s, t in product((1, -1), repeat=2))
    return tuple(rows)


def literal_loss(rows, word):
    return sum(not any(word[abs(lit)] == (lit > 0) for lit in clause) for clause in rows)


def old_optimum(rows):
    best = len(rows)
    for bits in product(range(2), repeat=9):
        word = dict(enumerate(bits, 1))
        price = literal_loss(rows[:4], word)
        for i in range(8):
            block = rows[4+4*i:8+4*i]
            price += min(literal_loss(block, {**word, 10+2*i:s, 11+2*i:t})
                         for s, t in product(range(2), repeat=2))
        best = min(best, price)
    return best


def order_literals(rows):
    """Minimize new equal directions against previously placed occurrences."""
    previous = {}
    ordered = []
    for row in rows:
        chosen = min(permutations(row), key=lambda r: sum(previous.get(abs(v)) == i for i,v in enumerate(r)))
        previous.update({abs(v): i for i,v in enumerate(chosen)})
        ordered.append(chosen)
    return tuple(ordered)


def size_control(rows, normalized=False):
    inst = independent_squares(rows)
    m = len(rows)
    v = len(set(inst.owners))
    repeated = len(inst.owners)-3*m
    groups = len(inst.rows)
    assert inst.size == 7*m+2*repeated and groups == 21*m-2*v+6*repeated
    proper = 30*(4*inst.size+74*groups)
    assert proper == 30*(1582*m-148*v+452*repeated) <= 77340*m
    if normalized:
        assert 3*repeated <= 3*m-v and proper <= 55644*m
    return inst, proper, repeated


def switch_colors(instance, broken):
    b = len(instance.owners)
    original_sites = 3*len(instance.old)
    bits = [int(v == 1 and (not broken or i < 6)) for i, v in enumerate(instance.owners)]
    neighbors = defaultdict(set)
    for a, c, _, _ in instance.rows:
        if max(a, c) < b:
            neighbors[a].add(c)
            neighbors[c].add(a)
    for i in range(original_sites, b):
        assert len(neighbors[i]) == 2
        bits[i] = bits[min(neighbors[i])]
    colors = [d*v for d, v in zip(instance.directions, bits)] + [0]*b
    for j in range(len(instance.old)):
        terms = instance.rows[-3*len(instance.old)+3*j:][:3]
        colors.append(min(range(4), key=lambda c: sum(
            min(square_cost(c, colors[v], p, q, t) for t in range(4)) for _, v, p, q in terms)))
    return colors


def from_clones(clones, clauses):
    clones = np.asarray(clones, dtype=np.uint8).reshape((-1, 3))
    signals = clones ^ (clauses < 0)
    data = np.zeros(18*len(clauses)+1, dtype=np.uint8)
    ports = data[1:].reshape((-1, 3, 6))
    ports[:, :, 0] = clones
    ports[:, :, 1] = 1-clones
    ports[:, :, 2] = signals
    ports[:, :, 3] = 1
    ports[np.arange(len(clauses)), signals.argmax(axis=1), 3] = 0
    return data


class RegisteredLayout:
    def __init__(self, instance):
        self.instance = instance
        _, _, self.program, enc = old_source(instance.size, instance.rows)
        program = self.program
        self.original = np.asarray(enc.original, dtype=np.int32)
        self.proper = np.asarray(enc.rows, dtype=np.int32)
        self.rings = enc.rings
        r = self.original.size
        self.next = np.empty(r, dtype=np.int32)
        for ring in enc.rings.values():
            self.next[ring] = ring[1:] + ring[:1]

        # A positive token denotes one old variable. A negative token
        # denotes one old clause. Zero denotes uncharged auxiliary work.
        b = len(instance.owners)
        self.group = []
        self.owner = np.zeros(program.n+1, dtype=np.int32)
        for v in range(instance.size):
            token = instance.owners[v % b] if v < 2*b else -(1+v-2*b)
            self.owner[2*v+1:2*v+3] = token
        for k, (u, v, _, _) in enumerate(instance.rows):
            if u >= 2*b:
                token = -(1+u-2*b)
            elif b <= u and b <= v:
                token = 0
            else:
                token = instance.owners[u]
                assert instance.owners[v % b] == token
            self.group.append(token)
            a = 2*(instance.size+k)+1
            self.owner[a:a+2] = token
            a = program.input_count+1+11*k
            self.owner[a:a+11] = token
        assert program.n == program.input_count+11*len(self.group)
        assert len(self.original) == 2*program.n+48*len(self.group)
        assert len(self.proper) == 30*len(self.original)

    def encode(self, colors):
        inst, program = self.instance, self.program
        values = list(colors)
        for u, v, p, q in inst.rows:
            values.append(min(range(4), key=lambda t: square_cost(colors[u], colors[v], p, q, t)))
        roots = {2*j+1+i: c >> i & 1 for j, c in enumerate(values) for i in range(2)}
        base = np.ones(2*program.n+1, dtype=np.uint8)
        for i, bit in program.assignment(roots).items():
            base[program.n+i] = bit
        clones = base[np.abs(self.original)].ravel()
        return clones, from_clones(clones, self.original)

    def decode(self, word):
        inst, program = self.instance, self.program
        assert len(word) == 18*len(self.original)+1 and np.max(word) <= 1
        # Choose a legal high with the fewest presently served ports removed.
        ports = word[1:].reshape((-1, 6))
        inc, out, sig = ports[:, 0], ports[:, 1], ports[:, 2]
        neg = self.original.ravel() < 0
        clones = (out+sig*neg < inc+sig*~neg).astype(np.uint8)
        desc = np.flatnonzero(clones > clones[self.next])
        false = np.flatnonzero(~np.any(clones.reshape((-1, 3)) == (self.original > 0), axis=1))
        actual = 0
        for block in np.array_split(self.proper, 20):
            actual += np.count_nonzero(~np.any(word[np.abs(block)] == (block > 0), axis=1))
        assert len(desc)+len(false) <= actual
        dirty = set()
        for address in np.abs(self.original.ravel()[desc]):
            if address > program.n:
                dirty.add(int(self.owner[address-program.n]))
        for row in false:
            if row >= 2*program.n:
                dirty.add(self.group[(row-2*program.n)//48])
        dirty.discard(0)
        assert len(dirty) <= len(desc)+len(false)
        votes = Counter(lit for row in inst.old for lit in row)
        old = {}
        for i, v in enumerate(inst.owners):
            if v in old:
                continue
            if v in dirty:
                old[v] = int(votes[v] > votes[-v])
            else:
                roots = [1-int(clones[self.rings[program.n+2*i+1+k][0]]) for k in (0, 1)]
                color = roots[0]+2*roots[1]
                assert color in (0, inst.directions[i])
                old[v] = int(color != 0)
        failed = [j for j, row in enumerate(inst.old) if literal_loss([row], old)]
        for j in failed:
            assert -j-1 in dirty or any(abs(lit) in dirty for lit in inst.old[j])
        cap = sum(min(votes[v], votes[-v]) if v > 0 else 1 for v in dirty)
        assert len(failed) <= cap <= 2*actual
        return old, (len(failed), int(actual), len(desc), len(false), sorted(dirty))


def run():
    print("signed clauses, colors and independent private triples", selector_geometry(), flush=True)
    arbitrary_private_squares()
    rng = np.random.default_rng(55193)
    for hostile in (False, True):
        source = signed_source(hostile)
        inst, size, repeated = size_control(source)
        _, ordered_size, ordered_repeated = size_control(order_literals(source), True)
        assert size == 2614560 and repeated == 75
        print("literal ordering, intermediate switches and proper rows", (repeated, size),
              (ordered_repeated, ordered_size), flush=True)
        old_min = old_optimum(inst.old)
        assert old_min == 2*hostile
        layout = RegisteredLayout(inst)
        first, whole = layout.encode(switch_colors(inst, hostile))
        old, score = layout.decode(whole)
        assert set(old) == set(range(1, 26)) and literal_loss(inst.old, old) == old_min
        assert score[:2] == (2*hostile, int(hostile))
        print("negative sign, old optimum, regular rows, exact split control", hostile, old_min,
              len(layout.proper), score, flush=True)
        # Break the indexed base ring of x, a private partner ring, the
        # private field of a clamp and a definition inside a clause selector.
        n, b = layout.program.n, len(inst.owners)
        chosen = [1, 2*b+1, 2*inst.size+1, layout.program.input_count+1+11*(len(inst.rows)-1)]
        for v in chosen:
            mixed = first.copy()
            ring = layout.rings[n+v]
            mixed[ring[:max(1, len(ring)//2)]] ^= 1
            old, d = layout.decode(from_clones(mixed, layout.original))
            assert literal_loss(inst.old, old) == d[0]
            assert d[2] == 1 and old_min <= d[0] <= 2*d[1]
            print("single mixed ring", v, d[:4], flush=True)
        for flips in (1, 19, 512, 8192):
            altered = whole.copy()
            altered[rng.choice(np.arange(1, len(whole)), flips, replace=False)] ^= 1
            layout.decode(altered)
        for arbitrary in range(2):
            word = rng.integers(0, 2, len(whole), dtype=np.uint8)
            layout.decode(word)
        del layout


if __name__ == "__main__":
    run()
