"""Decide self-reducible SAT from adjacent pairs of uncalibrated, matching queries."""

from fractions import Fraction

from masked_gibbs_bits_on_a_common_query_distribution import MaskedParityPrint


def printed_restriction(clauses, variables, prefix):
    """Enforce the supplied prefix in a fixed inventory of proper ternary rows."""
    if len(prefix) > variables or any(x not in (0, 1) for x in prefix):
        raise ValueError("invalid variable prefix")
    s, t = variables + 1, variables + 2
    rows = list(clauses)
    for i in range(variables):
        v = i + 1
        if i < len(prefix):
            fixed = v if prefix[i] else -v
            rows.extend((fixed, a, b) for a in (s, -s) for b in (t, -t))
        else:
            rows.extend(((v, s, t), (-v, s, t)) * 2)
    return tuple(rows)


def pair_relation(left, right):
    """Possible two node answers under one common, unknown energy bit."""
    return frozenset(2 * a + b for a, b in zip(left, right, strict=True))


def relation_costs(counts, target):
    """Minimum first-coordinate, second-coordinate and total Hamming errors."""
    first = second = total = 0
    for relation, mass in counts.items():
        differences = [point ^ target for point in relation]
        first += mass * min(d >> 1 for d in differences)
        second += mass * min(d & 1 for d in differences)
        total += mass * min(d.bit_count() for d in differences)
    return first, second, total


def plausible_pairs(counts, tolerance):
    mass = sum(counts.values())
    if not mass or not 0 <= tolerance < Fraction(1, 5):
        raise ValueError("positive match mass and tolerance below one fifth required")
    allowed = set()
    for target in range(4):
        first, second, total = relation_costs(counts, target)
        if max(2 * first, 2 * second, total) <= 2 * tolerance * mass:
            allowed.add(target)
    return frozenset(allowed)


def decide_from_edges(variables, leaf, edge_relation, prefix=()):
    """Every supplied relation must have size at most two and contain the true pair."""
    prefix = tuple(prefix)
    while len(prefix) < variables:
        maps = []
        for child in (0, 1):
            relation = edge_relation(prefix, child)
            if not 1 <= len(relation) <= 2 or any(v not in range(4) for v in relation):
                raise ValueError("no usable binary relation")
            by_parent = {corner >> 1: corner & 1 for corner in relation}
            if len(by_parent) == 1:
                return next(iter(by_parent))
            maps.append((by_parent[0], by_parent[1]))
        possible = [z for z in (0, 1) if z == (maps[0][z] | maps[1][z])]
        if len(possible) == 1:
            return possible[0]
        if len(possible) == 0 or (0, 1) not in maps:
            raise ValueError("relations contradict the parent OR")
        prefix += (maps.index((0, 1)),)
    return int(leaf(prefix))


def decide_from_tapes(variables, leaf, emit, matches, prefix=()):
    """Use a supplied selector or read its tapes from a purported certificate."""
    def relation(node, bit):
        child = node + (bit,)
        r, s = matches(node, child)
        w, d = emit(node, r)
        v, e = emit(child, s)
        if w != v:
            raise ValueError("the two complete queries differ")
        return pair_relation(d, e)

    return decide_from_edges(variables, leaf, relation, prefix)


def verified_word(variables, leaf, decide):
    """A false proposed decision can never cause an invalid output word to pass."""
    prefix = ()
    for _ in range(variables):
        branch = 0 if decide(prefix + (0,)) else 1
        prefix += (branch,)
    return prefix if leaf(prefix) else None


def cycle_clauses(signs, length):
    rows = []
    pad = length + 1
    for i in range(length):
        u, v = i + 1, (i + 1) % length + 1
        if signs & (1 << i):
            v = -v
        for a, b in ((-u, v), (u, -v)):
            rows.extend(((a, b, pad), (a, b, -pad)))
    return tuple(rows)


class PhysicalCycleEncoder:
    """Two actual packet choices with level-dependent sets of readable helper tags."""

    def __init__(self, signs, length, extra_bits, decorated, *, excluded_bank=0):
        if (type(length) is not int or length < 3 or not 0 <= signs < 1 << length
                or type(extra_bits) is not int or extra_bits < 0):
            raise ValueError("invalid signed cycle or switch count")
        if excluded_bank and (excluded_bank < 3 or (excluded_bank - 1) & (excluded_bank - 2)):
            raise ValueError("the excluded bank needs a power-of-two number of allowed tags")
        self.signs = signs
        self.length = length
        self.variables = length + 1
        self.extra_bits = extra_bits
        self.excluded_bank = excluded_bank
        tag_count = excluded_bank or (self.variables + 2)
        self.tag_bits = (tag_count - 1).bit_length()
        self.printing = MaskedParityPrint(length, self.tag_bits + extra_bits, decorated)
        self.clauses = cycle_clauses(signs, length)

    def tags(self, prefix):
        depth = len(prefix)
        if not self.excluded_bank:
            return depth, depth + 1
        return tuple(v for v in range(self.excluded_bank) if v != depth % self.excluded_bank)

    def known(self, prefix):
        limit = min(len(prefix), self.length)
        for i in range(limit - 1):
            if (prefix[i] ^ prefix[i + 1]) != ((self.signs >> i) & 1):
                return 0
        if limit == self.length:
            return int((prefix[self.length - 1] ^ prefix[0]) == ((self.signs >> (self.length - 1)) & 1))
        return None

    def leaf(self, prefix):
        if len(prefix) != self.variables:
            raise ValueError("the old assignment is incomplete")
        return all(any(prefix[abs(v) - 1] == (v > 0) for v in row) for row in self.clauses)

    def emit(self, prefix, tape):
        u, v, rank, extra = tape
        tags = self.tags(prefix)
        if not 0 <= rank < len(tags) or not 0 <= extra < (1 << self.extra_bits):
            raise ValueError("tape outside the tag or switch range")
        mask = tags[rank] | (extra << self.tag_bits)
        return self.emit_switches(prefix, u, v, mask)

    def emit_switches(self, prefix, u, v, switches):
        if len(prefix) > self.variables or any(bit not in (0, 1) for bit in prefix):
            raise ValueError("invalid old prefix")
        query, pad = self.printing.encode(self.signs, self.length, u, v, switches)
        known = self.known(prefix)
        return query, ((known, known) if known is not None else (pad, pad ^ 1))

    def match(self, left, right):
        a, b = self.tags(left), self.tags(right)
        common = min(set(a).intersection(b))
        return (0, 0, a.index(common), 0), (0, 0, b.index(common), 0)

    def couple(self, left, right, tape):
        """Transport one uniform tape, aligning all common tags and remaining fields."""
        a, b = self.tags(left), self.tags(right)
        u, v, rank, extra = tape
        tag = a[rank]
        if tag not in b:
            missing = sorted(set(a).difference(b))
            tag = sorted(set(b).difference(a))[missing.index(tag)]
        return tape, (u, v, b.index(tag), extra)
