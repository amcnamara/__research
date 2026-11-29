"""Encode the two answers on a SAT restriction edge in one original printed Gibbs mean."""

from collections import Counter, defaultdict
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import chain, combinations, repeat
from math import isqrt, lcm

from arithmetic_routing_and_numbered_native_rows import IndexedNativePrint
from exact_probe_separators import components
from intersecting_physical_queries_on_sat_restrictions import printed_restriction

GAP = F(1, 8) - F(1, 4096)
ACCURACY = F(1, 1 << 26)
CHILD_SHARE = F(97, 128)
SECOND_CUT = F(229, 1024)
EDIT_RADIUS = F(1, 1 << 32)
MAX_DECORATED_ROWS_PER_OLD = 16 * 25 * (124 * 7 // 2 + 156 * 24)
ANSWERS = ((1, 1), (1, 0), (0, 0))


def _compact(rows, start):
    rows = tuple(tuple(c) for c in rows)
    if not rows or any(len(c) != 3 or any(type(v) is not int or not v for v in c)
                       or len({abs(v) for v in c}) != 3 for c in rows):
        raise ValueError("expected nonempty proper ternary clauses")
    names = sorted({abs(v) for c in rows for v in c})
    mapping = {name: start + i for i, name in enumerate(names)}
    compact = tuple(tuple(mapping[abs(v)] if v > 0 else -mapping[abs(v)] for v in c) for c in rows)
    return compact, mapping


def polarity_gauge(weighted):
    signed = Counter()
    for row, count in weighted.items():
        for v in row:
            signed[v] += count
    return frozenset(v for v in signed if v > 0 and signed[v] > signed[-v])


def gate_hub_inventory(weighted):
    """Count literal gate and hub blocks before enumerating repeated old rows."""
    source = Counter()
    m = sum(weighted.values())
    positives = 0
    for row, count in weighted.items():
        for v in row:
            source[abs(v)] += count * (1 + (v > 0))
            positives += count * (v > 0)
    gates = 2 * m + positives
    source[0] = 2 * gates + 2 * m
    hubs = 4 * (m + positives) + sum((1 + isqrt(d - 1))**2 for d in source.values())
    return gates, hubs


@dataclass(frozen=True)
class ThreeLevelPrint:
    weighted: tuple
    body_rows: int
    old_rows: int
    gates: int
    hubs: int
    gauge: frozenset
    copies: int

    def row_count(self, decorated):
        block = 25 if decorated else 19
        return 16 * block * (124 * self.gates + 156 * self.hubs)

    def thresholds(self, decorated):
        rows = self.row_count(decorated)
        offset = 4 * self.gates
        return ((offset + F(3 * self.old_rows, 32)) / rows,
                (offset + SECOND_CUT * self.body_rows) / rows)

    def symbol(self, mean, decorated):
        one, two = self.thresholds(decorated)
        return int(mean >= one) + int(mean >= two)

    def source(self):
        return chain.from_iterable(repeat(row, count) for row, count in self.weighted)

    def printing(self, decorated):
        native = IndexedNativePrint(self.source(), decorated)
        if native.rows != self.row_count(decorated) or len(native.invert) != self.gates or native.hub_count != self.hubs:
            raise ArithmeticError("the compact and literal inventories differ")
        return native


def combine_gap_sources(parent, child):
    """Each supplied compiler output has minimum zero or at least GAP times its length."""
    return weighted_gap_print(parent, child, (31, 97), ThreeLevelPrint)


def weighted_gap_print(parent, child, shares, layout_type):
    """Join disjoint proper blocks at positive integer weights summing to 128."""
    if len(shares) != 2 or any(type(j) is not int or j <= 0 for j in shares) or sum(shares) != 128:
        raise ValueError("expected two positive shares totaling 128")
    parent, first = _compact(parent, 1)
    child, second = _compact(child, len(first) + 1)
    adj = defaultdict(set)
    for row in chain(parent, child):
        for u, v in combinations(map(abs, row), 2):
            adj[u].add(v)
            adj[v].add(u)
    reps = sorted(min(block) for block in components(adj, adj))
    guard = len(first) + len(second) + 1
    bridges = [(u, v, guard) for u, v in zip(reps, reps[1:])]
    unit = lcm(len(parent), len(child))
    lift = max(1, (256 * len(bridges) + 128 * unit - 1) // (128 * unit))
    unit *= lift
    body = 128 * unit
    weighted = Counter()
    for rows, share in zip((parent, child), shares):
        for row in rows:
            weighted[row] += share * unit // len(rows)
    weighted.update(bridges)
    gauge = polarity_gauge(weighted)
    weighted = {tuple(-v if abs(v) in gauge else v for v in row): count for row, count in weighted.items()}
    old = body + len(bridges)
    copies = 1
    while True:
        current = {row: copies * count for row, count in weighted.items()}
        gates, hubs = gate_hub_inventory(current)
        if hubs <= 24 * copies * old:
            break
        if copies == 1 << 14:
            raise ArithmeticError("square padding exceeds the uniform bound")
        copies *= 2
    return layout_type(tuple(current.items()), copies * body, copies * old, gates, hubs, gauge, copies)


def scaled_band(symbol, old_per_body=1 + F(1, 256), rows_per_old=MAX_DECORATED_ROWS_PER_OLD,
                accuracy=ACCURACY, edit_fraction=0):
    """Interval for (N * estimated_mean - 4G)/body_rows, including numerical error."""
    if symbol not in range(3) or edit_fraction < 0:
        raise ValueError("invalid energy symbol or edit fraction")
    share = (F(0), CHILD_SHARE, F(1))[symbol]
    return scaled_share_band(share, old_per_body, rows_per_old, accuracy, edit_fraction)


def scaled_share_band(share, old_per_body, rows_per_old, accuracy, edit_fraction):
    """Loss interval for any total body share occupied by gap-NO blocks."""
    lo, hi = share * GAP, share / 8
    density = rows_per_old * old_per_body
    if edit_fraction:
        thermal = 2 * (old_per_body + 4 * hi / 3) / 369 + old_per_body / (1 << 65)
    else:
        thermal = 2 * (old_per_body + 4 * hi / 3) / 497 + old_per_body / (1 << 100)
    return (2 * lo - (accuracy + edit_fraction) * density,
            2 * hi + thermal + (accuracy + 7 * edit_fraction) * density)


def energy_interval(layout, minimum, decorated):
    """Bound the true mean using the exact old minimum on an exhaustively checked fixture."""
    n = layout.row_count(decorated)
    base = F(4 * layout.gates + 2 * minimum, n)
    correction = 2 * (layout.old_rows + F(4 * minimum, 3)) / (497 * n)
    tail = F(1, 4 * (25 if decorated else 19) * (1 << 123)) + F(8192, 1 << 256)
    return base, base + correction + tail


def incident_edge(prefix, variables, tape):
    if tape not in (0, 1, 2, 3) or len(prefix) > variables or not variables or any(v not in (0, 1) for v in prefix):
        raise ValueError("invalid node or two-bit edge selector")
    prefix = tuple(prefix)
    if len(prefix) == variables or (prefix and tape >= 2):
        return prefix[:-1], prefix, 1
    return prefix, prefix + (tape % 2,), 0


def matching_tapes(parent, child):
    if len(child) != len(parent) + 1 or tuple(child[:-1]) != tuple(parent) or child[-1] not in (0, 1):
        raise ValueError("expected an adjacent parent and child")
    return child[-1], 2


def write_query(clauses, variables, prefix, tape, gap_compiler):
    """Apply a deterministic proper perfect-versus-GAP compiler to both fixed-size restrictions."""
    p, c, role = incident_edge(prefix, variables, tape)
    first = gap_compiler(printed_restriction(clauses, variables, p))
    second = gap_compiler(printed_restriction(clauses, variables, c))
    return combine_gap_sources(first, second), tuple(pair[role] for pair in ANSWERS)


def verified_from_means(clauses, variables, gap_compiler, estimate, decorated, trials=1):
    """Read one zero-child edge at each step and validate the original signed clauses."""
    if type(trials) is not int or trials < 1 or trials % 2 == 0:
        raise ValueError("the number of independent mean estimates must be positive and odd")
    prefix = ()
    for _ in range(variables):
        layout, _ = write_query(clauses, variables, prefix, 0, gap_compiler)
        samples = sorted(estimate(layout, decorated) for _ in range(trials))
        symbol = layout.symbol(samples[trials // 2], decorated)
        if symbol == 2:
            return None
        prefix += (int(symbol == 1),)
    correct = all(any(prefix[abs(v) - 1] == (v > 0) for v in row) for row in clauses)
    return prefix if correct else None


def switch_formula(a, b):
    """The first variable selects between A and A AND B, preserving proper triples."""
    a, first = _compact(a, 2)
    b, second = _compact(b, 2 + len(first))
    rows = list(a)
    fresh = 2 + len(first) + len(second)
    for x, y, z in b:
        rows.extend(((-1, x, fresh), (-fresh, y, z)))
        fresh += 1
    return tuple(rows), fresh - 1
