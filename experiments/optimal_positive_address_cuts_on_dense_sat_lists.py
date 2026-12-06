"""Exact radii for a positive readout of each complemented unique SAT bit."""

from collections import deque
from dataclasses import dataclass
from itertools import combinations, permutations, product

from hamming_weight_census_on_distinct_signed_sat_rows import saturated_rows
from matched_components_at_the_clause_cutoff import maximum_matching


def literal_leq(a, b):
    return (a > 0 or b < 0) and abs(a) & abs(b) == abs(a)


def embedding(left, right, ordered=False):
    for image in ((right,) if ordered else permutations(right)):
        if all(literal_leq(a, b) for a, b in zip(left, image, strict=True)):
            return tuple(image)
    return None


def forbidden(scope, word):
    return tuple(-v if word >> (v-1) & 1 else v for v in scope)


@dataclass
class AddressCut:
    n: int
    site: int
    ordered: bool
    lower_word: int
    upper_word: int
    deficit: int
    generators: tuple
    pairs: tuple
    threshold: int

    def flags(self, row):
        return any(embedding(clause, row, self.ordered) is not None for clause in self.generators)

    def comparable_lists(self, removed=None):
        if removed is None:
            removed = self.deficit
        lower = saturated_rows(self.n, self.lower_word)
        upper = set(saturated_rows(self.n, self.upper_word))
        common = [(r, r) for r in lower if r in upper]
        pairs = common + list(self.pairs)
        length = len(lower)-removed
        if not 0 <= length <= len(pairs):
            raise ValueError("the requested length exceeds the exact comparison matching")
        return tuple(a for a, _ in pairs[:length]), tuple(b for _, b in pairs[:length])


def optimal_address_cut(n, site, *, ordered=False):
    if n < 3 or not 1 <= site <= n:
        raise ValueError("expected a named variable of a proper ternary list")
    upper_word = 1 << (site-1)
    lower_word = ((1 << n)-1) ^ upper_word
    scopes = tuple(combinations(range(1, n+1), 3))
    left = [forbidden(s, upper_word) for s in scopes]
    right = [forbidden(s, lower_word) for s in scopes]
    lookup = {s: j for j, s in enumerate(scopes)}
    target_literals = forbidden(range(1, n+1), lower_word)
    possible = {lit: tuple(abs(b) for b in target_literals if literal_leq(lit, b))
                for lit in set(v for row in left for v in row)}
    incidence = []
    for row in left:
        neighbors = set()
        for image in product(*(possible[lit] for lit in row)):
            if len(set(image)) == 3:
                scope = tuple(sorted(image))
                if not ordered or image == scope:
                    neighbors.add(lookup[scope])
        incidence.append(tuple(sorted(neighbors)))
    matched, owner = maximum_matching(range(len(left)), incidence)
    exposed = set(range(len(left)))-matched.keys()
    reached = set(exposed)
    queue = deque(exposed)
    while queue:
        for j in incidence[queue.popleft()]:
            other = owner[j]
            if other not in reached:
                reached.add(other)
                queue.append(other)

    # Here lower exclusive rows have just the named site's optional negative sign.
    # Remove comparable generators to keep the fixed positive row predicate small.
    bases = []
    for row in sorted((left[j] for j in reached),
                      key=lambda r: (sum(abs(v).bit_count()+(v < 0) for v in r), r)):
        if not any(embedding(b, row, ordered) is not None for b in bases):
            bases.append(row)
    pairs = tuple((left[i], embedding(left[i], right[j], ordered)) for i, j in sorted(matched.items()))
    result = AddressCut(n, site, ordered, lower_word, upper_word, len(exposed), tuple(bases), pairs, 0)
    result.threshold = 1+sum(result.flags(row) for row in saturated_rows(n, upper_word))
    return result


def address_classes(n, site):
    if n < 3 or not 1 <= site <= n:
        raise ValueError("expected one of at least three variable names")
    lower, upper, other = [], [], []
    for a in range(1, n + 1):
        if a == site:
            continue
        if a & site == a:
            lower.append(a)
        elif a & site == site:
            upper.append(a)
        else:
            other.append(a)
    return lower, upper, other


def site_radius(n, site):
    """Return the best single-row test and its sharp puncture boundary."""
    from math import comb

    lower, upper, _ = address_classes(n, site)
    l, u = len(lower), len(upper)
    wide = max(l, u)
    old = comb(n - 1 - min(l, u), 2)
    gain = l * u - comb(wide, 2)
    if gain > 0:
        return ("four" if l <= u else "three"), old + gain
    return ("all" if l <= u else "any"), old


def row_flag(row, site, kind):
    flags = []
    for lit in row:
        a = abs(lit)
        outside = bool(a & ~site)
        includes = a & site == site
        flags.append((outside or (includes and lit < 0),
                      includes and (outside or lit < 0)))
    if kind == "all":
        return all(p for p, q in flags)
    if kind == "any":
        return any(q for p, q in flags)
    return sum(p + q for p, q in flags) >= {"three": 3, "four": 4}[kind]


def simple_zero_wire(circuit, n, m, site, kind, d):
    from named_clique_witnesses_on_ordinary_edge_permissions import sorted_thresholds

    p = n.bit_length()
    constant_scopes = sum(row_flag(scope, site, kind)
                          for scope in combinations(range(1, n + 1), 3))
    row_wires = []
    for j in range(m):
        wires = []
        for k in range(3):
            start = (3 * j + k) * (p + 1)
            covers = circuit.fold(8, (start + z for z in range(p) if site >> z & 1), 1)
            outside = circuit.fold(14, (start + z for z in range(p) if not site >> z & 1), 0)
            sign = start + p
            if kind != "any":
                wires.append(circuit.gate(14, (outside, circuit.gate(8, (covers, sign)))))
            if kind != "all":
                wires.append(circuit.gate(8, (covers, circuit.gate(14, (outside, sign)))))
        if kind == "all":
            flag = circuit.fold(8, wires, 1)
        elif kind == "any":
            flag = circuit.fold(14, wires, 0)
        else:
            flag = sorted_thresholds(circuit, wires)[3 if kind == "three" else 4]
        row_wires.append(flag)
    return sorted_thresholds(circuit, row_wires)[7 * constant_scopes + 3 * d + 1]


def positive_cut_circuit(n, removed=0):
    """Compile all complemented outputs first, then the shared inverter for the witness."""
    from math import comb
    from circuit_degrees_on_a_linear_sketch_syndrome import Circuit
    from fair_coin_circuits_for_named_matching_witnesses import invert_all

    rules = [site_radius(n, site) for site in range(1, n + 1)]
    if not 0 <= removed < min(d for _, d in rules):
        raise ValueError("comparable unique lists or ambiguity at this radius")
    m = 7 * comb(n, 3) - removed
    circuit = Circuit(3 * m * (n.bit_length() + 1))
    zero_bits = [simple_zero_wire(circuit, n, m, site, kind, d)
                 for site, (kind, d) in enumerate(rules, 1)]
    return circuit, zero_bits, invert_all(circuit, zero_bits)


def common_upper_circuit(n, removed):
    """Use one shared puncture-count switch per distinct sole upper name."""
    from math import comb
    from circuit_degrees_on_a_linear_sketch_syndrome import Circuit
    from fair_coin_circuits_for_named_matching_witnesses import invert_all
    from named_clique_witnesses_on_ordinary_edge_permissions import sorted_thresholds

    b = comb(n - 1, 2)
    if not 0 <= removed < b:
        raise ValueError("the unique word needs fewer than B punctures")
    p = n.bit_length()
    m = 7 * comb(n, 3) - removed
    circuit = Circuit(3 * m * (p + 1))
    zero_bits = []
    phases = {}
    both = n - 2
    apart = b - both

    def contains(row, slot, mask):
        start = (3 * row + slot) * (p + 1)
        return circuit.fold(8, (start + z for z in range(p) if mask >> z & 1), 1)

    for site in range(1, n + 1):
        kind, d = site_radius(n, site)
        if removed < d:
            zero_bits.append(simple_zero_wire(circuit, n, m, site, kind, d))
            continue
        _, upper, _ = address_classes(n, site)
        if len(upper) != 1:
            raise ValueError("a vulnerable site has multiple strict upper addresses")
        top, = upper
        if top not in phases:
            top_slots = [tuple(contains(j, k, top) for k in range(3)) for j in range(m)]
            top_rows = [circuit.fold(14, slots, 0) for slots in top_slots]
            late = sorted_thresholds(circuit, top_rows)[7 * b - both + 1]
            early = circuit.gate(1, (late,))
            phases[top] = top_slots, top_rows, early, late
        top_slots, top_rows, early, late = phases[top]
        either_rows, both_rows = [], []
        for j, top_slot in enumerate(top_slots):
            negatives = [circuit.gate(8, (contains(j, k, site), (3 * j + k) * (p + 1) + p))
                         for k in range(3)]
            either_rows.append(circuit.fold(14, [top_rows[j], *negatives], 0))
            both_rows.append(circuit.fold(14, (circuit.gate(8, (top_slot[k], negatives[h]))
                                               for k in range(3) for h in range(3) if k != h), 0))
        early_read = sorted_thresholds(circuit, either_rows)[7 * b + 3 * apart - both + 1]
        late_read = sorted_thresholds(circuit, both_rows)[3 * both + 1]
        zero_bits.append(circuit.gate(14, (circuit.gate(8, (early, early_read)),
                                           circuit.gate(8, (late, late_read)))))
    return circuit, zero_bits, invert_all(circuit, zero_bits)


def context_moves(lower, upper, other):
    """Disjoint left and right contexts. Each tuple is a lower, an upper and a bystander."""
    reverse = len(lower) > len(upper)
    small, large = (upper, lower) if reverse else (lower, upper)
    moves = [(a, b, k) for a, b in zip(small, large) for k in other]
    for j, a in enumerate(small):
        moves.extend((a, large[j], k) for k in small[j + 1:])
    s = len(large)
    for j, stay in enumerate(large):
        outgoing = [large[(j + d) % s] for d in range(1, (s - 1) // 2 + 1)]
        if s % 2 == 0 and j < s // 2:
            outgoing.append(large[j + s // 2])
        moves.extend((a, b, stay) for a, b in zip(small, outgoing))
    if reverse:
        return [(b, a, k) for a, b, k in moves]
    return moves


def one_bit_comparison(n, site, removed=None):
    """Genuine equal-length clause lists with comparable raw bits and opposite named bit."""
    lower, upper, other = address_classes(n, site)
    _, radius = site_radius(n, site)
    if removed is None:
        removed = radius
    x = sum(1 << (a - 1) for a in upper)
    y = x | 1 << (site - 1)
    rows = saturated_rows(n, x)
    allowed = set(saturated_rows(n, y))
    pairs = [(row, row) for row in rows if row in allowed]
    for a, b, k in context_moves(lower, upper, other):
        pairs.append((forbidden((a, site, k), y), forbidden((site, b, k), x)))
    assert len(pairs) == len(rows) - radius
    if not radius <= removed <= len(rows):
        raise ValueError("requested length lies outside the comparison construction")
    chosen = pairs[:len(rows) - removed]
    return (x, tuple(a for a, _ in chosen)), (y, tuple(b for _, b in chosen))


def stitched_witness_chain(n, site, removed, comparison=None):
    """Glue sign-only moves to both prescribed endpoints of the raw address increase."""
    from hamming_weight_census_on_distinct_signed_sat_rows import flip_missing_sign
    from sat_witness_inversions_on_permissions_and_binary_addresses import row_holds

    left, right = one_bit_comparison(n, site, removed) if comparison is None else comparison
    prefix = [left]
    word, rows = left
    for k in range(1, n + 1):
        bit = 1 << (k - 1)
        if word & bit:
            continue
        word |= bit
        rows = tuple(tuple(-v if abs(v) == k else v for v in row)
                     if not row_holds(row, word) else row for row in rows)
        prefix.append((word, rows))
    yield from reversed(prefix)
    word, rows = right
    yield word, rows
    for k in range(1, n + 1):
        bit = 1 << (k - 1)
        if word & bit:
            rows = tuple(flip_missing_sign(rows, word, k))
            word ^= bit
            yield word, rows
