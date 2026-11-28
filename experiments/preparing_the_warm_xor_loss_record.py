"""Classical reversible-circuit data for preparation of the eta=7/8 XOR record."""

from collections import Counter, defaultdict, deque


def parse_packets(clauses):
    """Recover signed rows in sorted scope order from their four forbidden corners."""
    packets = defaultdict(list)
    for clause in clauses:
        ordered = sorted(clause, key=abs)
        scope = tuple(map(abs, ordered))
        if len(scope) != 3 or len(set(scope)) != 3 or 0 in scope:
            raise ValueError("expected proper ternary clauses")
        corner = sum((literal < 0) << k for k, literal in enumerate(ordered))
        packets[scope].append(corner)
    names = sorted({v for scope in packets for v in scope})
    index = {v: i for i, v in enumerate(names)}
    rows, signs = [], 0
    for scope, corners in sorted(packets.items()):
        parities = {v.bit_count() % 2 for v in corners}
        if len(corners) != 4 or len(set(corners)) != 4 or len(parities) != 1:
            raise ValueError("each XOR packet needs four distinct forbidden corners of one parity")
        signs |= (1 ^ parities.pop()) << len(rows)
        rows.append(tuple(index[v] for v in scope))
    if not rows:
        raise ValueError("empty XOR instance")
    return tuple(names), tuple(rows), signs


def default_soft_rounds(size):
    ceiling_log = (2 * size - 1).bit_length()
    return 2 * ceiling_log.bit_length() + 4


def dyadic_t(precision):
    """Floor 2^precision (1-sqrt(7/8))/(1+sqrt(7/8)) by integer comparisons."""
    if precision < 0:
        raise ValueError("negative precision")
    unit = 1 << precision
    low, high = 0, unit
    while high - low > 1:
        mid = (high + low) // 2
        if 8 * (unit - mid) ** 2 >= 7 * (unit + mid) ** 2:
            low = mid
        else:
            high = mid
    return low


def selected_bits(word):
    while word:
        bit = word & -word
        yield bit.bit_length() - 1
        word ^= bit


def xor_masks(masks, word):
    result = 0
    for i in selected_bits(word):
        result ^= masks[i]
    return result


def parity_weights(pairs, syndrome_bit):
    """Return the two weights for the missing parent bit at one parity check."""
    even, odd = 1, 0
    for zero, one in pairs:
        even, odd = even * zero + odd * one, even * one + odd * zero
    return (odd, even) if syndrome_bit else (even, odd)


class CoreDecoder:
    def __init__(self, rows, hard_rounds=8, soft_rounds=None, *, allow_pairs=False,
                 marking_depth=None):
        self.rows = tuple(tuple(row) for row in rows)
        count = len(self.rows)
        if not count or min(min(row) for row in self.rows) < 0:
            raise ValueError("expected nonempty rows with nonnegative variable identifiers")
        allowed_sizes = (2, 3) if allow_pairs else (3,)
        if any(len(row) not in allowed_sizes or len(set(row)) != len(row) for row in self.rows):
            raise ValueError("invalid core row size or repeated variable")
        self.hard = hard_rounds
        self.soft = default_soft_rounds(count) if soft_rounds is None else soft_rounds
        if min(self.soft, self.hard) < 0:
            raise ValueError("negative message depth")
        self.masks = tuple(sum(1 << v for v in row) for row in self.rows)
        incidence = defaultdict(list)
        graph = defaultdict(list)
        for i, row in enumerate(self.rows):
            for slot, v in enumerate(row):
                incidence[v].append((i, slot))
                graph[i].append(count + v)
                graph[count + v].append(i)
        if max(map(len, incidence.values())) > 24:
            raise ValueError("the core check degree exceeds 24")

        depth = self.hard + self.soft
        if marking_depth is None:
            marking_depth = depth
        if marking_depth < depth:
            raise ValueError("marked balls must contain the complete decoding neighborhood")
        self.bad = tuple(i for i in range(count)
                         if self.cyclic_ball(graph, i, 2 * marking_depth + 1))
        bad_set = set(self.bad)
        self.good = tuple(i for i in range(count) if i not in bad_set)
        self.pivots = {}
        for i in self.bad:
            residual, combination = self.reduce(self.masks[i])
            if residual:
                self.pivots[residual.bit_length() - 1] = (residual, combination ^ (1 << i))
        self.independent = len(self.pivots) == len(self.bad)

        self.branches = {}
        needed = {(i, 0) for i in self.good}
        self.levels = [needed]
        for _ in range(depth):
            children = set()
            for i, parent in needed:
                key = (i, parent)
                if key not in self.branches:
                    self.branches[key] = tuple(
                        (v, tuple(edge for edge in incidence[v] if edge[0] != i))
                        for slot, v in enumerate(self.rows[i]) if slot != parent)
                for _, edges in self.branches[key]:
                    children.update(edges)
            needed = children
            self.levels.append(needed)
        self.levels.reverse()

    @staticmethod
    def cyclic_ball(graph, root, radius):
        parent = {root: None}
        pending = deque([(root, 0)])
        while pending:
            site, depth = pending.popleft()
            if depth >= radius:
                continue
            for other in graph[site]:
                if other == parent[site]:
                    continue
                if other in parent:
                    return True
                parent[other] = site
                pending.append((other, depth + 1))
        return False

    def reduce(self, residual):
        combination = 0
        while residual:
            row = self.pivots.get(residual.bit_length() - 1)
            if row is None:
                break
            residual ^= row[0]
            combination ^= row[1]
        return residual, combination

    def decode(self, syndrome):
        hard = {key: 0 for key in self.levels[0]}
        for layer in self.levels[1:self.hard + 1]:
            updated = {}
            for key in layer:
                if len(self.rows[key[0]]) == 2:
                    updated[key] = 0
                    continue
                votes = []
                for v, edges in self.branches[key]:
                    prediction = (syndrome >> v) & 1
                    for edge in edges:
                        prediction ^= hard[edge]
                    votes.append(prediction)
                updated[key] = votes[0] & votes[1]
            hard = updated
        weights = {}
        for key, bit in hard.items():
            if len(self.rows[key[0]]) == 2:
                weights[key] = (895, 1)
            else:
                weights[key] = (1, 16383) if bit else (16383, 1)
        for layer in self.levels[self.hard + 1:]:
            updated = {}
            for key in layer:
                zero, one = 895, 1
                for v, edges in self.branches[key]:
                    a, b = parity_weights((weights[e] for e in edges), (syndrome >> v) & 1)
                    zero, one = zero * a, one * b
                updated[key] = (zero, one)
            weights = updated
        good_word = sum((weights[i, 0][1] > weights[i, 0][0]) << i for i in self.good)
        residual, completion = self.reduce(syndrome ^ xor_masks(self.masks, good_word))
        return good_word if residual else good_word ^ completion


class RecordDecoder:
    """Decode the row subset from a full old-bit syndrome on the private-leaf family."""

    def __init__(self, clauses, hard_rounds=8, soft_rounds=None):
        self.names, self.rows, self.signs = parse_packets(clauses)
        degree = Counter(v for row in self.rows for v in row)
        self.masks = tuple(sum(1 << v for v in row) for row in self.rows)
        self.core_indices, self.private = [], []
        for i, row in enumerate(self.rows):
            unique = [v for v in row if degree[v] == 1]
            if not unique:
                self.core_indices.append(i)
            elif len(unique) == 2:
                self.private.append((i, unique[0]))
            else:
                raise ValueError("expected a regular core with two private variables per added row")
        self.core = CoreDecoder([self.rows[i] for i in self.core_indices], hard_rounds, soft_rounds)

    def decode(self, syndrome):
        private = sum(((syndrome >> v) & 1) << i for i, v in self.private)
        core_word = self.core.decode(syndrome ^ xor_masks(self.masks, private))
        return private | sum(1 << self.core_indices[i] for i in selected_bits(core_word))

    def loss(self, old_word):
        predicted = sum(((mask & old_word).bit_count() % 2) << i
                        for i, mask in enumerate(self.masks))
        return (predicted ^ self.signs).bit_count()
