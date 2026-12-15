"""Exact public choices on translated crosses under the original binary hash.

Take the signed r1847 input. Work over individual binary indicators throughout.
The routines used to choose a word get both sparse, numbered trial arrays.
Enumeration, compiler metadata and supplied original words are checks only.
"""

from collections import Counter, defaultdict
from itertools import combinations, product
from random import Random

import networkx as nx

from a_center_in_a_signed_cross_of_solutions import center, pattern, source
from choosing_a_hash_for_signed_three_way_choices import binary_rank
from naming_a_multiparty_dnf_term_in_public_clause_activations import public_rows, verify
from one_activation_body_for_all_hashes_and_parity_masks import HashBody, parity
from passive_histories_on_a_public_noise_verifier import read_source
from reading_a_forced_mask_by_searching_the_public_hash_bucket import parse, solve


def group_parities(width, rows):
    """Collapse equal nonzero columns, keeping each class parity, plus a free class.

    Each row stores its affine RHS in its low bit and then its coefficients.
    A dependent RHS is checked here. A contradiction yields no patterns.
    """
    groups = defaultdict(list)
    for i in range(width):
        v = sum((a >> (i + 1) & 1) << h for h, a in enumerate(rows))
        groups[v].append(i)
    zero = groups.pop(0, [])
    groups = tuple(groups.values())
    compressed = tuple((a & 1) | sum((a >> (g[0]+1) & 1) << (j+1)
                                    for j, g in enumerate(groups)) for a in rows)
    pivots = {}
    for row in compressed:
        while row > 1:
            i = row.bit_length()-1
            if i not in pivots:
                pivots[i] = row
                break
            row ^= pivots[i]
        if row == 1:
            return groups, zero, None, iter(())
    free = tuple(i for i in range(1, len(groups)+1) if i not in pivots)

    def targets():
        for guess in range(1 << len(free)):
            y = 1 | sum((guess >> j & 1) << i for j, i in enumerate(free))
            for i, row in sorted(pivots.items()):
                y |= parity(row & y) << i
            assert all(not parity(row & y) for row in compressed)
            yield y >> 1
    return groups, zero, len(free), targets()


def one_hot_parities(k, classes, target):
    """One trit vertex per clause, one port per position, and parity cliques."""
    graph = nx.Graph()
    graph.add_nodes_from(range(4*k))
    for i in range(3*k):
        graph.add_edge(i, 3*k + i//3)
    for j, group in enumerate(classes):
        ports = list(group)
        if (len(group) ^ (target >> j)) & 1:
            dummy = 4*k + j
            graph.add_node(dummy)
            ports.append(dummy)
        graph.add_edges_from(combinations(ports, 2))
    mate = nx.max_weight_matching(graph, maxcardinality=True)
    if 2*len(mate) != len(graph):
        return None
    y = sum(1 << min(a, b) for a, b in mate if 3*k <= max(a, b) < 4*k)
    assert all((y >> (3*j) & 7).bit_count() == 1 for j in range(k))
    assert all(sum(y >> i & 1 for i in g) % 2 == (target >> j & 1)
               for j, g in enumerate(classes))
    return y


def one_hot(k, rows):
    """Return any one-hot solution, excess, and number of matching calls."""
    groups, zero, e, options = group_parities(3*k, rows)
    calls = 0
    for y in options:
        # Exactly k ports leave their clique, including the formerly free class.
        target = y | ((parity(y) ^ (k & 1)) << len(groups))
        calls += 1
        digits = one_hot_parities(k, (*groups, zero), target)
        if digits is not None:
            assert all(not parity(r & (2*digits+1)) for r in rows)
            return digits, e, calls
    return None, e, calls


def choose(data, rows):
    """Solve both arms in their original coordinates. Input includes all RHSs."""
    f, k, s, u, v = data
    c = center(*data)
    shift = 3*k
    tritmask = (1 << shift)-1

    # Arm with fixed trits. Substitution leaves unrestricted binary names.
    fixed = c & tritmask
    answer = solve(f, tuple(((a >> (1+shift)) << 1) | parity(a & (2*fixed+1))
                            for a in rows))
    if answer is not None:
        return fixed | (answer[0] << shift), None, 0

    # Arm with fixed binary names. Undo all literal signs before matching.
    fixed = (u << shift) | s
    matrix = tuple((a & (2*tritmask)) | parity(a & (2*fixed+1)) for a in rows)
    digits, e, calls = one_hot(k, matrix)
    return (digits ^ fixed if digits is not None else None), e, calls


def receive(n, trials):
    """Return an actual old word and marked bit or report a dead history.

    The blank body uses no private information. Validate both signed trials.
    """
    template = HashBody(n, [])
    _, rows, history, mask = parse(template, trials)
    data = pattern(n, read_source(template, trials[0]))
    p = HashBody(n, source(*data))
    if trials != public_rows(p, None, history):
        raise ValueError("mismatched numbered trials")
    x, e, calls = choose(data, rows)
    if x is None:
        return center(*data), None, e, calls
    b = history[-1] ^ parity(mask & p.field.tag(x, p.t))
    assert p.verified(x)
    assert all(not parity(row & (2*x+1)) for row in rows)
    assert verify(p, history, b, trials[b], p.complete(history, b, [x]))
    return center(*data), (x, b), e, calls


def signed_rows(masks, rhs, signs):
    return tuple((m << 1) | ((rhs >> j & 1) ^ parity(m & signs))
                 for j, m in enumerate(masks))


def old_words(data):
    f, k, s, u, v = data
    yield from (center(f, k, s, a, v) for a in range(1 << f))
    yield from (center(f, k, s, u, t) for t in product(range(3), repeat=k) if t != v)


def matches(rows, w):
    return all(parity((2*w+1) & a) == 0 for a in rows)


def histories(data, masks, rhs, probe, polarities, *, exhaustive):
    f, k, s, u, v = data
    n = f + 3*k
    p = HashBody(n, source(*data))
    old = tuple(old_words(data))
    assert set(old) == {x for x in range(1 << n) if p.verified(x)}
    samples = lifts = 0
    split = Counter()
    for d in rhs:
        rows = signed_rows(masks, d, s)
        live = [x for x in old if matches(rows, x)]
        if exhaustive:
            # These affordable signed controls include a genuine rank check.
            reduced = rows + signed_rows(tuple(7 << (3*i) for i in range(k)),
                                          (1 << k)-1, s)
            assert solve(n, reduced)[1] == len(rows)+k
            assert all(solve(n, reduced + (probe | b,)) is not None for b in (0, 1))
        for z in polarities:
            h = p.history(len(rows), 4, [*rows]+[0]*(p.q-1-len(rows)), probe, z)
            trials = public_rows(p, None, h)
            c, result, excess, calls = receive(n, trials)
            assert c == center(*data)
            possible = {(x, z ^ parity(probe & p.field.tag(x, p.t))) for x in live}
            assert (result in possible if possible else result is None)
            if excess is not None:
                assert 1 <= calls <= 1 << excess
            labels = {b for _, b in possible}
            split[d, z] = (tuple(sorted(labels)), len(live), excess, calls)
            samples += 1
            # Check the opposite signed array and the exposed center directly.
            # Full possible-word counts above use all old words, without sampling.
            for x in {c, *live} if exhaustive else old:
                for b in (0, 1):
                    got = verify(p, h, b, trials[b], p.complete(h, b, [x]))
                    assert got == ((x, b) in possible)
                    lifts += 1
    print("physical", n, "M", len(old), "names", p.n, "clauses", len(p.base),
          "paired inputs", samples, "marked lifts", lifts)
    return split


def anchor_test():
    # Distinct (T,a,b), (T,a,c), (T,b,c) slots. The T path has two edges.
    masks = (9, 72, 18, 132, 288)
    data = (4, 3, 173, 10, (0, 0, 0))
    assert len(masks) == (3**3 + 2**4 - 1).bit_length()-1
    counts = histories(data, masks, range(32), 4, (0, 1), exhaustive=True)
    for d in range(32):
        bits, n, excess, _ = counts[d, 0]
        assert counts[d, 1][:2] == (tuple(sorted(1-b for b in bits)), n)
        assert (excess == 1 if d else (n, excess) == (16, None))
    histogram = Counter(n for (d, z), (_, n, _, _) in counts.items() if z == 0)
    print("anchor counts", histogram, {d: counts[d, 0] for d in (1, 2, 4, 6)})
    assert histogram == {0: 9, 1: 18, 2: 4, 16: 1}
    assert all(len(counts[d, 0][0]) == 2 for d in range(32) if counts[d, 0][1] == 2)
    for d, wanted in [(1, (0,)), (2, (1,)), (4, (0, 1)), (6, ())]:
        assert counts[d, 0][0] == wanted
    # Every possible pair of branch-feasibility bits appears one RHS flip
    # from the same panel at d=10.
    near = {(10 ^ (1 << i)): counts[10 ^ (1 << i), 0][0] for i in range(5)}
    assert near == {11: (), 8: (0, 1), 14: (0,), 2: (1,), 26: (0,)}
    print("one RHS flip at ten", near)

    data = (2, 2, 45, 2, (2, 1))
    assert center(*data) == 185
    d = 1 ^ parity(9 & data[2])
    assert signed_rows((9,), d, data[2]) == (19,)
    counts = histories(data, (9,), (d,), 18, (0, 1), exhaustive=False)
    assert all(counts[d, z][:3] == ((1-z,), 4, 0) for z in (0, 1))

def random_mixing(rows, rng):
    """Apply invertible row additions, then add redundant public rows."""
    result = list(rows)
    if len(result) > 1:
        for _ in range(5*len(result)):
            i, j = rng.sample(range(len(result)), 2)
            result[i] ^= result[j]
        result.extend((0, result[0] ^ result[-1]))
    rng.shuffle(result)
    return tuple(result)


def matrix_tests():
    """Compare every one-hot tuple on small matrices, including inconsistent rows."""
    rng = Random(113)
    cases = 0
    calls = 0
    for k in range(1, 6):
        data = (2, k, rng.randrange(1 << (3*k)), rng.randrange(4), (0,)*k)
        digits = tuple(sum(1 << (3*j+t) for j, t in enumerate(d))
                       for d in product(range(3), repeat=k))
        old = tuple(old_words(data))
        for _ in range(50):
            rows = tuple(rng.randrange(2 << (3*k)) for _ in range(rng.randrange(10)))
            truth = set(x for x in digits if matches(rows, x))
            e = None
            for i, panel in enumerate((rows, random_mixing(rows, rng))):
                x, gap, price = one_hot(k, panel)
                assert x in truth if truth else x is None
                if i == 0:
                    e = gap
                assert e == gap
                if gap is not None:
                    assert 1 <= price <= 1 << gap
                calls += price
                cases += 1
            mixed = tuple(rng.randrange(2 << (3*k + 2)) for _ in range(rng.randrange(10)))
            truth = set(x for x in old if matches(mixed, x))
            x, _, _ = choose(data, mixed)
            assert x in truth if truth else x is None
    # All 96 coordinates are repeated after mixing. Two ports per class.
    k = 32
    w = sum(1 << (3*i) for i in range(k))
    panels = tuple(3 << (2*i) for i in range(48))
    rows = signed_rows(panels, 0, w)
    dense = random_mixing(rows, rng)
    assert min(sum(row >> (i+1) & 1 for row in dense) for i in range(3*k)) > 1
    x, gap, price = one_hot(k, dense)
    assert x is not None and matches(rows, x) and (gap, price) == (0, 1)
    print("row mixing", cases, "matching calls", calls, "dense", len(dense),
          "rows on", 3*k, "positions at excess", gap, "cost", price)

class Program:
    """Fixed signed cross with the same independent path positions at every query.

    The bits in slots are signed, 1-based literals of three different names
    from 1..inputs. Activating a clause changes just one visible RHS bit.
    Taps below are signed occurrences, adjusted when reading the physical mask.
    """

    def __init__(self, inputs, slots):
        self.inputs = inputs
        self.slots = tuple(slots)
        self.indices = inputs
        self.locations = defaultdict(list)
        self.k = 0
        self.links = []
        self.pins = []
        self.aux = []
        self.relays = []
        for j, clause in enumerate(self.slots):
            a, b, c = clause
            assert len(set(map(abs, clause))) == 3
            assert min(map(abs, clause)) >= 1 and max(map(abs, clause)) <= inputs
            t = self.nor(a, b)
            falsified = self.nor(-t, c)
            i = self.block()
            self.use(i, falsified)
            # (falsified, activation, uniquely forced slack).
            self.pins.append((i+1, 2 << j))
        assert set(range(1, inputs+1)) <= set(self.locations)
        self.taps = [self.locations[i][0] for i in range(1, inputs+1)]
        for occurrences in self.locations.values():
            self.connect(occurrences)
        # In each anchor a,b,c are forced zero in true solutions. Give their
        # spare third occurrence to an activation or one propagation constant.
        for i, (port, delta) in enumerate(self.pins):
            if i % 3 == 0:
                free = self.anchor()
            self.link(free[i % 3], port, delta)
        while len(self.links) != self.width():
            heavy = len(self.links) > self.width()
            a, _, _ = self.anchor()
            if heavy:
                self.link(a, self.block(), 1)
        # Give anchors and copy rows low public numbers, for reproducible DPLL
        # branch order. No compiler annotations are needed by the checks below.
        order = self.aux + self.relays
        late = set(order)
        order.extend(i for i in range(self.k) if i not in late)
        ren = {3*j+l: 3*i+l for i, j in enumerate(order) for l in range(3)}
        assert len(order) == self.k and len(ren) == 3*self.k
        self.links = [(ren[a], ren[b], d) for a, b, d in self.links]
        self.taps = [(ren[a], d) for a, d in self.taps]
        self.f = self.width()-1
        # A nonconstant sign frame and the distinguished all-zero trit vector.
        self.signs = sum(1 << i for i in range(3*self.k) if i % 7 in (1, 3, 4))
        self.data = (self.f, self.k, self.signs, (1 << self.f)-1, (0,)*self.k)
        self.n = 3*self.k+self.f
        self.check_shape()

    def width(self):
        # The binary arm has exactly 2^floor(log_2(3^k)) words.
        return (3**self.k).bit_length()

    def fresh(self):
        self.indices += 1
        return self.indices

    def block(self):
        self.k += 1
        return 3*(self.k-1)

    def use(self, slot, wire):
        self.locations[abs(wire)].append((slot, int(wire < 0)))

    def add(self, args):
        start = self.block()
        for i, wire in enumerate(args):
            self.use(start+i, wire)

    def nor(self, a, b):
        r, s, t, z = (self.fresh() for _ in range(4))
        self.add((a, r, t))
        self.add((b, s, t))
        self.add((r, s, z))
        return t

    def link(self, a, b, d=0):
        assert a//3 != b//3
        self.links.append((a, b, d))

    def connect(self, occurrences):
        # Each relay is (x_i, not x_{i+1}, 0). Endpoints carry two old uses,
        # internal clones carry one. All links are across different trits.
        group = []
        for i, x in enumerate(occurrences):
            group.append(x)
            if len(group) == 2 and len(occurrences)-i > 2:
                start = self.block()
                self.relays.append(start//3)
                self.pins.append((start+2, 0))
                self.path([*group, (start, 0)])
                group = [(start+1, 1)]
        self.path(group)

    def path(self, group):
        assert len(group) <= 3
        for (a, x), (b, y) in zip(group, group[1:]):
            self.link(a, b, x ^ y)

    def anchor(self):
        start = self.block()
        self.block()
        self.block()
        self.aux.extend((start//3+i for i in range(3)))
        for i, j in ((0, 3), (3, 6), (1, 4), (2, 7), (5, 8)):
            self.link(start+i, start+j)
        return start+4, start+7, start+8

    def rows(self, code):
        assert 0 <= code < 1 << len(self.slots)
        return tuple((2 << a) | (2 << b) |
                     (parity(((code << 1) | 1) & d) ^
                      parity(((1 << a) | (1 << b)) & self.signs))
                     for a, b, d in self.links)

    def check_shape(self):
        data = self.rows(0)
        m = len(data)
        assert m == (3**self.k + (1 << self.f) - 1).bit_length()-1
        assert binary_rank([r >> 1 for r in data]+[7 << (3*j) for j in range(self.k)]) == m+self.k
        g = nx.Graph()
        g.add_edges_from((a, b) for a, b, _ in self.links)
        assert all(a//3 != b//3 for a, b in g.edges)
        assert nx.is_forest(g) and g.size() == m
        sizes = Counter(len(c) for c in nx.connected_components(g))
        assert max(sizes) <= 3
        self.excess = sizes[3]
        assert Counter(d for _, _, d in self.links if d > 1) == Counter(
            2 << j for j in range(len(self.slots)))
        binary = center(*self.data)
        assert any(not matches((row,), binary) and d < 2
                   for row, (_, _, d) in zip(data, self.links, strict=True))

    def marker(self, i=0):
        tap, disp = self.taps[i]
        return 2 << tap, disp ^ (self.signs >> tap & 1)

    def original(self, x):
        return sum(((x >> tap & 1) ^ (self.signs >> tap & 1) ^ d) << j
                   for j, (tap, d) in enumerate(self.taps))

def enumerate_trits(data, rows):
    """Independent small test using only signed occurrence pairs on the cross.

    Given two indicator positions and any one-hot value of a trit, the other
    indicator is fixed. Propagate single trit domains, otherwise split on the
    first public trit. This is an exponential check, not the bounded reader.
    """
    f, k, s, u, v = data
    assert not matches(rows, center(*data))
    neighbors = defaultdict(list)
    for r in rows:
        t = r >> 1
        assert t.bit_count() == 2 and t < 1 << (3*k)
        a, b = (t & -t).bit_length()-1, t.bit_length()-1
        assert a//3 != b//3
        d = (r & 1) ^ parity(t & s)
        for i, j in ((a, b), (b, a)):
            neighbors[i//3].append((1 << (i % 3), j//3, 1 << (j % 3), d))

    def extend(domains, i):
        while i < k and domains[i].bit_count() == 1:
            i += 1
        if i == k:
            word = sum(y << (3*j) for j, y in enumerate(domains)) ^ s ^ (u << (3*k))
            assert matches(rows, word)
            yield word
            return
        for bit in (1, 2, 4):
            if domains[i] & bit:
                trial = list(domains)
                trial[i] = bit
                q = [i]
                valid = True
                while valid and q:
                    v = q.pop()
                    for a, j, b, d in neighbors[v]:
                        value = d ^ int(trial[v] == a)
                        was = trial[j]
                        trial[j] &= b if value else 7 ^ b
                        if trial[j] == 0:
                            valid = False
                            break
                        if was != trial[j] and trial[j].bit_count() == 1:
                            q.append(j)
                if valid:
                    yield from extend(trial, i+1)
    yield from extend((7,)*k, 0)


def all_clauses(n):
    return [tuple(-i if neg else i for i, neg in zip(names, signs, strict=True))
            for names in combinations(range(1, n+1), 3) for signs in product(range(2), repeat=3)]


def reference(n, clauses, code):
    """Only a check. Never supplied to either receiver."""
    return [x for x in range(1 << n) if all(
        not (code >> j & 1) or any(bool(x >> (abs(lit)-1) & 1) ^ (lit < 0) for lit in c)
        for j, c in enumerate(clauses))]


def activation(clauses, subset):
    # For the three-input full table each signed clause excludes one assignment.
    return sum((sum(1 << (abs(x)-1) for x in c if x < 0) not in subset) << j
               for j, c in enumerate(clauses))


def first_matching_index(k, rows, word):
    """The exact position of a specified feasible word in the receiver loop.

    Recover the same independent columns directly from the right, independently
    of the RHS back-substitution. A free direction is one skipped column.
    """
    masks = defaultdict(int)
    for i in range(3*k):
        g = sum((a >> (i+1) & 1) << j for j, a in enumerate(rows))
        if g:
            masks[g] |= 1 << i
    piv = {}
    # group_parities pivots from the highest class index downwards.
    free = []
    for v in reversed(masks):
        z = v
        while z and z.bit_length() in piv:
            z ^= piv[z.bit_length()]
        if z:
            piv[z.bit_length()] = z
        else:
            free.append(v)
    return len(free), 1+sum(parity(masks[c] & word) << j for j, c in enumerate(reversed(free)))


def large_check(p, code):
    rows = p.rows(code)
    # Project the full signed cross. At the chosen positions the binary arm
    # is impossible. The readout is a raw-bit mask of weight one.
    probe, z = p.marker()
    survivors = list(enumerate_trits(p.data, rows))
    for word in survivors:
        assert z ^ parity(probe & (2*word)) == (p.original(word) & 1)
    expected = reference(p.inputs, p.slots, code)
    assert sorted(map(p.original, survivors)) == expected
    return survivors


def programs():
    # One source, width, positions and probe. Only eight RHS bits vary.
    p = Program(3, all_clauses(3))
    f, k, s, u, t = p.data
    rows = p.rows(0)
    assert all(sum(a != b for a, b in zip(rows, p.rows(1 << j), strict=True)) == 1
               for j in range(len(p.slots)))
    assert pattern(p.n, source(*p.data)) == p.data
    flags = Counter()
    table = {}
    for code in range(256):
        survivors = large_check(p, code)
        labels = {p.original(w) & 1 for w in survivors}
        flags[tuple(sorted(labels))] += 1
        table[code] = labels
    assert flags == {(): 1, (0,): 15, (1,): 15, (0, 1): 225}
    print("fixed program", p.n, "old names", k, "trits", f, "bits",
          len(rows), "pairs", p.excess, "extra columns", dict(flags))
    for x in (0, 1):
        code = activation(p.slots, {x})
        w, = large_check(p, code)
        panel = tuple(a ^ parity((a >> 1) & s) for a in p.rows(code))
        raw = (w ^ s) & ((1 << (3*k))-1)
        index = first_matching_index(k, panel, raw)
        g, _, e, guesses = group_parities(3*k, panel)
        guess = next(guesses)
        assert e == p.excess == index[0] and index[1] > (1 << 40)
        assert first_matching_index(k, panel, sum(
            ((guess >> j) & 1) << ports[0] for j, ports in enumerate(g))) == (e, 1)
        print("one accepting input", x, "syndrome", code, "first match (symbolic)", index)
    paths(table, p.slots)
    rng = Random(20261215)
    p = Program(4, all_clauses(4))
    counts = []
    for code in (0, *(rng.getrandbits(32) for _ in range(9)), (1 << 32)-1):
        counts.append(len(large_check(p, code)))
    print("four inputs", p.n, "names", p.k, "trits", len(p.links), "rows",
          p.excess, "extra columns", counts)


def paths(table, slots):
    """All SAT sets on two bits, and every reader path that misses the set.

    Codes encode unrestricted choices, including dead and flexible histories.
    A prefix test constrains the marker at bit zero to be the next bit of w.
    """
    costs = Counter()
    for char in range(1, 16):
        words = {x for x in range(4) if char >> x & 1}
        for y in range(4):
            path = []
            for j in range(2):
                allowed = {(w << 1) | (w >> j & 1) for w in words
                           if (w ^ y) & ((1 << j)-1) == 0}
                c = activation(slots, allowed)
                feasible = table[c]
                assert feasible == {x & 1 for x in allowed}
                path.append((y >> j & 1, feasible))
            absent = [i for i, (a, labels) in enumerate(path) if a not in labels]
            assert bool(absent) == (y not in words)
            if absent:
                a, labels = path[absent[0]]
                assert labels == {1-a}
                assert all(not z for _, z in path[absent[0]+1:])
                costs[len(absent)] += 1
    print("failed path absences", costs)
    assert costs == {1: 16, 2: 12}


if __name__ == "__main__":
    matrix_tests()
    programs()
    anchor_test()
