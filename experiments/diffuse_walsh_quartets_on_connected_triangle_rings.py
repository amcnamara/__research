"""Read the nonedge factors of a triangle ring and construct actual diffuse optimal spin words."""

from itertools import combinations


class TriangleRingWalsh:
    def __init__(self, groups, edges, pair_bit):
        self.groups = tuple(map(tuple, groups))
        self.length = len(self.groups[0])
        self.full = (1 << self.length) - 1
        self.pair_bit = pair_bit
        self.columns = {}
        adj = [set() for group in groups]
        for i, j in edges:
            adj[i].add(j)
            adj[j].add(i)
        self.tips = tuple(i for i, row in enumerate(adj) if len(row) == 2)
        h = len(self.tips)
        if h < 4 or h & (h - 1) or len(adj) != 3 * h or any(len(g) != self.length for g in groups):
            raise ValueError("expected a power-of-two ring of triangles with equal cluster sizes")
        contacts = set(range(len(adj))).difference(self.tips)
        if any(len(adj[i]) != 3 or len(adj[i] & contacts) != 2 for i in contacts):
            raise ValueError("each contact must have one tip and two contact neighbors")
        for tip in self.tips:
            a, b = adj[tip]
            if a not in contacts or b not in contacts or b not in adj[a]:
                raise ValueError("a degree-two tip must complete a triangle")
        root = min(contacts)
        colors, queue = {root: 0}, [root]
        for i in queue:
            for j in adj[i] & contacts:
                bit = 1 ^ colors[i]
                if j not in colors:
                    colors[j] = bit
                    queue.append(j)
                elif colors[j] != bit:
                    raise ValueError("the contact cycle is not even")
        if colors.keys() != contacts:
            raise ValueError("the contact cycle must be connected")
        self.contacts = colors
        tip = self.tips[0]
        left = min(adj[tip])
        self.cells = []
        for _ in self.tips:
            right, = adj[tip] - {left}
            self.cells.append((tip, left, right))
            left, = (adj[right] & contacts) - {left}
            tip, = adj[left] - contacts

    def uniform_old_cut(self, rng):
        while True:
            transitions = [rng.randrange(3) == 0 for _ in self.cells]
            if sum(transitions) % 2 == 0:
                break
        bits = [0] * len(self.groups)
        current = rng.randrange(2)
        for (tip, left, right), transition in zip(self.cells, transitions):
            bits[left] = current
            bits[tip] = 1 ^ current if transition else rng.randrange(2)
            current ^= transition
            bits[right] = 1 ^ current
        return tuple(bits)

    @classmethod
    def from_recovered(cls, graph):
        model = graph.model
        index = {point: i for i, point in enumerate(model.weak)}
        changes = graph.base ^ model.center
        shift = {a: (changes >> (a - 1)) & 1 for a in index}
        def pair_bit(a, b):
            return int(model.pair_sign(index[a], index[b]) < 0) ^ shift[a] ^ shift[b]
        return cls(graph.groups, graph.edges, pair_bit)

    def _factors(self, i, j):
        a, b = self.groups[i], self.groups[j]
        corner = self.pair_bit(a[0], b[0])
        first = sum(self.pair_bit(v, b[0]) << n for n, v in enumerate(a))
        second = sum((self.pair_bit(a[0], v) ^ corner) << n for n, v in enumerate(b))
        if 2 * first.bit_count() != self.length or 2 * second.bit_count() != self.length:
            raise ValueError("two distinct tips must have a balanced nonedge block")
        return first, second

    def factor(self, i, j):
        key = (i, j) if i < j else (j, i)
        if key not in self.columns:
            self.columns[key] = self._factors(*key)
        return self.columns[key][int(i > j)]

    def is_plane(self, four):
        for i in four:
            a, b, c = [self.factor(i, j) for j in four if j != i]
            if ((a ^ b ^ c) not in (0, self.full)
                    or any(2 * (x ^ y).bit_count() != self.length for x, y in combinations((a, b, c), 2))):
                return False
        return True

    def quartet(self, four, signs):
        """Choose the six symmetric projections; the constant coefficients are then forced."""
        four = tuple(sorted(four))
        if len(set(four)) != 4 or not 0 <= signs < 64 or not self.is_plane(four):
            raise ValueError("expected a measured four-tip plane and six coefficient signs")
        columns = {i: [] for i in four}
        for index, (i, j) in enumerate(combinations(four, 2)):
            flip = self.full if (signs >> index) & 1 else 0
            columns[i].append(self.factor(i, j) ^ flip)
            columns[j].append(self.factor(j, i) ^ flip)
        rows = {}
        for i, (a, b, c) in columns.items():
            rows[i] = (a & b & c) if (a ^ b ^ c) == self.full else (a | b | c)
        return rows

    def bundles(self, matching):
        left = list(sorted(tuple(sorted(e)) for e in matching))
        pairs = []
        while left:
            a = left.pop(0)
            for i, b in enumerate(left):
                four = tuple(sorted(a + b))
                if self.is_plane(four):
                    left.pop(i)
                    pairs.append(four)
                    break
        return tuple(pairs)

    def matched_word(self, matching, signs):
        if sorted(v for e in matching for v in e) != sorted(self.tips):
            raise ValueError("matching must cover each tip exactly once")
        rows = [0] * len(self.groups)
        for i, bit in self.contacts.items():
            rows[i] = self.full if bit else 0
        for index, (i, j) in enumerate(matching):
            flip = self.full if (signs >> index) & 1 else 0
            rows[i], rows[j] = self.factor(i, j) ^ flip, self.factor(j, i) ^ flip
        return rows

    def sample(self, rng):
        order = list(self.tips)
        rng.shuffle(order)
        matching = tuple(sorted(tuple(sorted(order[i:i + 2])) for i in range(0, len(order), 2)))
        rows = self.matched_word(matching, rng.getrandbits(len(matching)))
        count = 0
        for four in self.bundles(matching):
            if rng.randrange(19) < 16:
                for i, mask in self.quartet(four, rng.getrandbits(6)).items():
                    rows[i] = mask
                count += 1
        return tuple(rows), count

    def port_word(self, base, rows):
        word = base
        for group, mask in zip(self.groups, rows, strict=True):
            for i, point in enumerate(group):
                word ^= ((mask >> i) & 1) << (point - 1)
        return word

    def diffuse_count(self, rows):
        total = 0
        for group, mask in zip(self.groups, rows, strict=True):
            origin = group[0]
            bits = {point ^ origin: (mask >> i) & 1 for i, point in enumerate(group)}
            total += any((bits[a] ^ bits[b] ^ bits[0]) != bits[a ^ b] for a in bits for b in bits)
        return total


def read_diffuse_count(decoded, law, full_word):
    graph = decoded.graph
    model = graph.model
    shifted = decoded.read_ports(full_word) ^ model.center
    support = min((shifted ^ phase for phase in model.g.linear), key=lambda bits: (bits.bit_count(), bits))
    relative = graph.base ^ model.center ^ (support & model.weak_mask)
    rows = [sum(((relative >> (a - 1)) & 1) << i for i, a in enumerate(group)) for group in law.groups]
    return law.diffuse_count(rows)


def sample_native_minimum(decoded, rng):
    graph = decoded.graph
    law = TriangleRingWalsh.from_recovered(graph)
    rows, marked = law.sample(rng)
    port = law.port_word(graph.base, rows)
    optimum = graph.baseline - graph.length**2 * (len(graph.edges) - len(law.tips))
    if graph.model.loss(port) != optimum:
        raise ArithmeticError("the constructed port word did not attain the measured optimum")
    return decoded.complete(port), marked
