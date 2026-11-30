"""Audit disjoint-piece cut orientations and reconstruct literal numbered SAT words."""

from bisect import bisect_right
from collections import Counter, defaultdict
from dataclasses import dataclass

from css_regular_recognition import linear_solve
from exterior_pair_waves_before_pivot_repair import role_rows
from weak_starts_from_the_signed_pivot_pair_quotient import received_pivot_quotient


def quartet_loss(counts, word):
    return sum(weights.get(1 ^ (sum(word[v] for v in scope) % 2), 0)
               for scope, weights in counts.items())


@dataclass
class Orientation:
    word: dict
    internal_loss: int
    fixed_crossing_loss: int
    fixed_crossing_mass: int
    mobile_mass: int
    gains: tuple
    greedy_loss: int
    initial_loss: int
    loss: int

    @property
    def doubled_fair_cost(self):
        return 2 * (self.internal_loss + self.fixed_crossing_loss) + self.mobile_mass


def price_orientations(counts, pieces, word):
    """Price every signed input row, including excluded vertices as singleton pieces."""
    owner = {}
    for i, piece in enumerate(pieces):
        for v in piece:
            if v in owner:
                raise ValueError("piece flips require a disjoint partition")
            owner[v] = i
    missing = sorted(set(word).difference(owner))
    for i, v in enumerate(missing, len(pieces)):
        owner[v] = i
    if owner.keys() != word.keys() or any(b not in (0, 1) for b in word.values()):
        raise ValueError("expected one reference bit per named site")

    internal = fixed = fixed_mass = mobile = 0
    groups = defaultdict(Counter)
    for scope, weights in counts.items():
        if len(scope) != 4 or any(v not in word for v in scope):
            raise ValueError("unknown quartet endpoint")
        if any(t not in (0, 1) or type(w) is not int or w < 0 for t, w in weights.items()):
            raise ValueError("expected a nonnegative integer count for each target")
        mask = base = 0
        for v in scope:
            mask ^= 1 << owner[v]
            base ^= word[v]
        if mask:
            mobile += sum(weights.values())
            for t, w in weights.items():
                groups[mask][t ^ base] += w
        elif len({owner[v] for v in scope}) == 1:
            internal += weights.get(base ^ 1, 0)
        else:
            fixed += weights.get(base ^ 1, 0)
            fixed_mass += sum(weights.values())

    equations = []
    gains = []
    greedy_loss = fixed + internal
    while groups:
        mask = max(groups, key=lambda m: (abs(groups[m][0] - groups[m][1]), -m))
        weights = groups.pop(mask)
        target = int(weights[1] > weights[0])
        gains.append(abs(weights[0] - weights[1]))
        greedy_loss += weights[target ^ 1]
        pivot = mask.bit_length() - 1
        equations.append((pivot, mask, target))
        reduced = defaultdict(Counter)
        for other, residual_weights in groups.items():
            eliminate = (other >> pivot) & 1
            reduced_mask = other ^ (mask if eliminate else 0)
            for bit, count in residual_weights.items():
                reduced[reduced_mask][bit ^ (eliminate & target)] += count
        groups = reduced

    flips = 0
    for pivot, mask, target in reversed(equations):
        flips |= (target ^ ((mask & flips).bit_count() % 2)) << pivot
    oriented = {v: b ^ ((flips >> owner[v]) & 1) for v, b in word.items()}
    initial = quartet_loss(counts, word)
    if (2 * greedy_loss != 2 * (internal + fixed) + mobile - sum(gains)
            or quartet_loss(counts, oriented) != greedy_loss):
        raise ArithmeticError("recovered orientation disagrees with its cut price")
    best = dict(word) if initial < greedy_loss else oriented
    return Orientation(best, internal, fixed, fixed_mass, mobile, tuple(gains),
                       greedy_loss, initial, min(initial, greedy_loss))


def bank_counts(stars, coordinates, all_pairs):
    """Read the two signed banks afresh, in their certified numbered order."""
    counts = defaultdict(Counter)
    for j, star in enumerate(stars.values()):
        pos = [row for row in star if row[0] > 0]
        neg = [row for row in star if row[0] < 0]
        addresses = range(225) if all_pairs else (j % 225,)
        for address in addresses:
            a, b = divmod(address, 15)
            terms = pos[a][1:] + neg[b][1:]
            target = 1
            scope = []
            for lit in terms:
                site, phase = coordinates[abs(lit)]
                scope.append(site)
                target ^= phase ^ int(lit < 0)
            counts[tuple(sorted(scope))][target] += 1
    return counts


def complete_literal_word(printed, rows, decorated, mapping, stars, exterior):
    """Choose actual pivot values, set all path bits, then evaluate the input clauses."""
    raw = dict(exterior)
    paid = 0
    for pivot, star in stars.items():
        losses = [0, 0]
        for p, a, b in star:
            if raw[abs(a)] == (a < 0) and raw[abs(b)] == (b < 0):
                losses[p < 0] += 1
        raw[pivot] = int(losses[0] > losses[1])
        paid += min(losses)
    return lift_literal_word(printed, rows, decorated, mapping, raw, paid)


def lift_literal_word(printed, rows, decorated, mapping, raw, paid):
    """Fill the private coordinates of a specified raw word and check its claimed cost."""
    anchor = max(abs(lit) for row in rows for lit in row) + 1
    bits = dict(raw)
    bits[anchor] = 0
    cursor = anchor
    for row in rows:
        state = 0
        for literal in row:
            previous = state
            state |= raw[abs(literal)] ^ (literal < 0)
            bits[cursor + 1] = state
            bits[cursor + 2] = bits[cursor + 3] = 1
            cursor += 3
            if decorated:
                cursor += 1
                bits[cursor] = previous ^ 1
        cursor += 1
        bits[cursor] = 0
    if mapping.keys() != bits.keys():
        raise ArithmeticError("incomplete path or pivot assignment")
    physical = {abs(lit): bits[v] ^ (lit < 0) for v, lit in mapping.items()}
    literal = sum(all(physical[abs(lit)] == (lit < 0) for lit in clause) for clause in printed)
    if literal != paid:
        raise ArithmeticError("source and literal native scores disagree")
    return physical, literal


def first_occurrence_frame(stars, coordinates):
    """Frame each type by a signed occurrence chosen using unsigned names alone."""
    first = {}
    for pivot, star in stars.items():
        for _, a, b in star:
            pair = tuple(sorted((abs(a), abs(b))))
            for lit in (a, b):
                v = abs(lit)
                site, phase = coordinates[v]
                key = (pivot, *pair, v)
                if site not in first or key < first[site][0]:
                    first[site] = key, phase ^ int(lit < 0)
    return {site: bit for site, (_, bit) in first.items()}


def audit_numbered_cut(printed, piece_builder, *, all_pairs=True, canonical_frame=False):
    """Call a supplied piece solver once. Independently price and literally score its result."""
    printed = tuple(printed)
    rows, decorated, mapping, checks, records, coordinates = received_pivot_quotient(printed)
    stars = role_rows(rows, set(checks.probes))
    cyclic = bank_counts(stars, coordinates, False)
    delivered = defaultdict(Counter)
    for sites, rhs, multiplicity in records:
        key = tuple(sorted(coordinates[v][0] for v in sites))
        correction = sum(coordinates[v][1] for v in sites) % 2
        delivered[key][rhs ^ correction] += multiplicity
    if cyclic != delivered:
        raise ArithmeticError("independent banks disagree with the received marked counts")
    full = bank_counts(stars, coordinates, True)
    observed = full if all_pairs else cyclic
    frame = first_occurrence_frame(stars, coordinates) if canonical_frame else {}
    evidence = {}
    for scope in sorted(observed):
        shift = sum(frame.get(v, 0) for v in scope) % 2
        evidence[scope] = Counter({bit ^ shift: count for bit, count in observed[scope].items()})
    pieces, reference = piece_builder(evidence)
    audit = price_orientations(evidence, pieces, reference)
    all_types = {v for scope in full for v in scope}
    complete_types = {v: audit.word.get(v, 0) ^ frame.get(v, 0) for v in all_types}
    word = {v: complete_types[coordinates[v][0]] ^ coordinates[v][1] for v in checks.sampler.names}
    completions = [complete_literal_word(printed, rows, decorated, mapping, stars,
                                         {v: b ^ flip for v, b in word.items()})
                   for flip in (0, 1)]
    bank_loss = quartet_loss(full, complete_types)
    costs = tuple(cost for _, cost in completions)
    if 137 * sum(costs) > 11 * bank_loss:
        raise ArithmeticError("full-bank bound failed its literal native check")
    return audit, bank_loss, completions, len(rows)


def heaviest_parity_certificate(counts):
    """Solve the observed largest-mass majority equations and charge all residual rows."""
    if not counts:
        raise ValueError("empty evidence table")
    vertices = sorted({v for scope in counts for v in scope})
    index = {v: i for i, v in enumerate(vertices)}
    heavy = max(sum(w.values()) for w in counts.values())
    equations = []
    bound = 0
    for scope, w in counts.items():
        zero, one = w.get(0, 0), w.get(1, 0)
        if zero + one == heavy:
            bound += min(zero, one)
            if zero != one:
                mask = 0
                for v in scope:
                    mask ^= 1 << index[v]
                equations.append((mask, int(one > zero)))
        else:
            bound += max(zero, one)
    solution = linear_solve(equations)
    if solution is None:
        return None
    word = {v: (solution >> i) & 1 for v, i in index.items()}
    if quartet_loss(counts, word) > bound:
        raise ArithmeticError("failed largest-mass parity certificate")
    return word, bound


def repeated_bank_counts(inventory, copies):
    """All 225 distinct comparisons of each received frame, at genuine multiplicity."""
    counts = defaultdict(Counter)
    for frame, repeats in inventory:
        if len(frame) != 60 or len(set(map(abs, frame))) != 60 or repeats < 1 or copies < 1:
            raise ValueError("expected positive multiplicities and 60 distinct physical sites")
        for left in range(0, 30, 2):
            for right in range(30, 60, 2):
                terms = frame[left:left+2] + frame[right:right+2]
                target = 1 ^ (sum(v < 0 for v in terms) % 2)
                counts[tuple(sorted(map(abs, terms)))][target] += repeats * copies
    return counts


class IndexedNativeWord:
    """Every actual numbered register of a repeated single-clone frame inventory."""

    def __init__(self, inventory, copies, exterior, decorated):
        self.decorated = bool(decorated)
        self.stride = 13 if decorated else 10
        self.exterior = exterior
        self.frames = []
        self.ends = []
        self.pivot_bits = []
        self.cost = 0
        self.pivots = 0
        for frame, repeats in inventory:
            paid = [0, 0]
            for j in range(0, 60, 2):
                if all(exterior[abs(v)] == (v < 0) for v in frame[j:j+2]):
                    paid[j >= 30] += 1
            self.pivots += repeats * copies
            self.ends.append(self.pivots)
            self.frames.append(frame)
            self.pivot_bits.append(int(paid[0] > paid[1]))
            self.cost += min(paid) * repeats * copies
        self.first = 1 + max(abs(v) for frame in self.frames for v in frame)
        self.anchor = self.first + self.pivots
        self.last = self.anchor + 30 * self.pivots * self.stride

    def bit(self, name):
        if not 1 <= name <= self.last:
            raise ValueError("register outside the numbered output")
        if name < self.first:
            return self.exterior[name]
        if name < self.anchor:
            return self.pivot_bits[bisect_right(self.ends, name - self.first)]
        if name == self.anchor:
            return 0
        ordinary_row, offset = divmod(name - self.anchor - 1, self.stride)
        pivot, j = divmod(ordinary_row, 30)
        group = bisect_right(self.ends, pivot)
        if offset == self.stride - 1:
            return 0
        position, port = divmod(offset, 3 + int(self.decorated))
        if port in (1, 2):
            return 1
        frame = self.frames[group]
        truth = [self.pivot_bits[group] ^ (j >= 15)]
        truth.extend(self.exterior[abs(v)] ^ (v < 0) for v in frame[2*j:2*j+2])
        if port == 0:
            return int(any(truth[:position+1]))
        return int(not any(truth[:position]))
