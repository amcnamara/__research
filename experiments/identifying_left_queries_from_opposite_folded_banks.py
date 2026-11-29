"""Recover finite signed query laws through conditioning on observed records of a star."""

from collections import Counter, defaultdict
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations, product
from math import prod

from css_regular_recognition import linear_solve
from joint_projection_clause_forest import binary_word, horn_word, minimal_clauses
from recover_signed_stars_from_pauli_fibers import recover
from recovering_signed_five_row_paths import recover_printed_junctions
from removing_copy_indices_from_complete_signed_stars import components, remove_indices
from rounding_named_pauli_clause_measurements import ordinary_loss
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word


def atom(a, b):
    x, y = sorted((abs(a), abs(b)))
    if x == y:
        raise ValueError("expected distinct raw exterior names")
    return x, y, int((a < 0) != (b < 0))


def without_replacement(bag, event, size):
    if len(event) > size:
        return Fraction()
    counts = Counter(event)
    numerator = 1
    for token, need in counts.items():
        have = bag[token]
        if have < need:
            return Fraction()
        numerator *= prod(range(have-need+1, have+1))
    return Fraction(numerator, prod(range(size-len(event)+1, size+1)))


class ObservedBanks:
    """The input describes only weighted, unordered pairs of exchangeable signed banks."""

    def __init__(self, weights):
        self.stars = []
        self.mass = 2*sum(weights.values())
        for star, weight in weights.items():
            first, second = [Counter(arm) for arm in star]
            if not first or sum(first.values()) != sum(second.values()) or weight <= 0:
                raise ValueError("expected positive, equal-size banks")
            self.stars.extend(((first, second, weight), (second, first, weight)))

    @classmethod
    def from_signed_stars(cls, weights):
        clean = Counter()
        for star, weight in weights.items():
            clean[tuple(sorted(tuple(sorted(atom(a, b) for a, b in arm)) for arm in star))] += weight
        return cls(clean)

    def condition(self, left, right):
        hits = Fraction()
        means = [Counter(), Counter()]
        diagonal = [Fraction(), Fraction()]
        for a, b, mass in self.stars:
            count = sum(a.values())
            weight = mass*without_replacement(a, left, count)*without_replacement(b, right, count)
            if not weight:
                continue
            hits += weight
            for side, (bank, event) in enumerate(((a, left), (b, right))):
                remaining = bank-Counter(event)
                size = count-len(event)
                if size < 2:
                    raise ValueError("leave at least two fresh samples in each bank")
                for key, n in remaining.items():
                    means[side][key] += weight*n/size
                diagonal[side] += weight*sum(n*(n-1) for n in remaining.values())/(size*(size-1))
        if not hits:
            return None
        means = [{key: value/hits for key, value in arm.items()} for arm in means]
        variance = tuple(diagonal[i]/hits-sum(p*p for p in means[i].values()) for i in (0, 1))
        return hits/self.mass, means, variance

    def identify(self, anchor_size, *, mixed_means=False):
        events = set()
        for a, b, _ in self.stars:
            choices = [set(combinations(sorted(arm.elements()), anchor_size)) for arm in (a, b)]
            events.update(product(*choices))
        records = {}
        for event in events:
            probability, means, variance = self.condition(*event)
            support = tuple(frozenset(arm) for arm in means)
            if support not in records:
                records[support] = (event, probability, means, variance)
        result = {}
        for support, (event, probability, means, variance) in records.items():
            if any(a <= support[0] and b <= support[1] and (a, b) != support for a, b in records):
                continue
            if min(variance) < 0:
                raise ValueError("the remaining draws violate the conditional mixture identity")
            pure = not any(variance)
            mass = probability/prod(arm[e] for arm, marks in zip(means, event) for e in marks) if pure else None
            result[support] = (mass, means if pure or mixed_means else None)
        return result

    def identify_supports(self, anchor_size):
        """Union fresh tokens after each witnessed anchor without using relative star weights."""
        events = {}
        for left, right, _ in self.stars:
            arms = []
            for bag in (left, right):
                if not 0 <= anchor_size < sum(bag.values()):
                    raise ValueError("leave a fresh token in each witnessed bank")
                marks = set(combinations(sorted(bag.elements()), anchor_size))
                arms.append([(m, (bag-Counter(m)).keys()) for m in marks])
            for (a, fresh_a), (b, fresh_b) in product(*arms):
                pair = events.setdefault((a, b), (set(), set()))
                pair[0].update(fresh_a)
                pair[1].update(fresh_b)
        patterns = {(frozenset(a), frozenset(b)) for a, b in events.values()}
        return {(a, b): (None, None) for a, b in patterns
                if not any(c <= a and d <= b and (c, d) != (a, b) for c, d in patterns)}


def consistent(edges, sites):
    links = defaultdict(dict)
    for a, b, h in edges:
        parity = 1 ^ h
        if links[a].setdefault(b, parity) != parity:
            return None
        links[b][a] = parity
    bits = {}
    for root in sites:
        if root in bits:
            continue
        bits[root] = 0
        stack = [root]
        while stack:
            a = stack.pop()
            for b, h in links[a].items():
                value = h ^ bits[a]
                if b in bits:
                    if bits[b] != value:
                        return None
                else:
                    bits[b] = value
                    stack.append(b)
    return bits


def bank_scopes(supports):
    """Group the signed records of each bank by their connected right-question scope."""
    pairs = set()
    for a, b in supports:
        pairs.add(tuple(sorted((tuple(sorted(a)), tuple(sorted(b))))))
    banks = sorted(pairs)
    adjacency = defaultdict(set)
    touches = defaultdict(set)
    for i, arms in enumerate(banks):
        for arm in arms:
            for x, y, _ in arm:
                adjacency[x].add(y)
                adjacency[y].add(x)
                touches[x].add(i)
                touches[y].add(i)
    scopes = []
    for scope in components(adjacency):
        indices = tuple(sorted(set.union(*(touches[x] for x in scope))))
        local = [[tuple(e for e in arm if e[0] in scope) for arm in banks[i]] for i in indices]
        scopes.append((scope, indices, local))
    return banks, scopes


def selector_relations(supports, width_cap=None):
    """Each connected exterior scope supplies an exact Boolean relation on its incident queries."""
    banks, scopes = bank_scopes(supports)
    relations = []
    for scope, indices, local in scopes:
        if width_cap is not None and len(indices) > width_cap:
            raise ValueError("a local exterior scope exceeds the enumeration cap")
        words = {(): {}}
        for depth, arms in enumerate(local):
            extended = {}
            for prefix in words:
                prior = [edges[side] for edges, side in zip(local[:depth], prefix)]
                for side, edges in enumerate(arms):
                    word = consistent((e for block in [*prior, edges] for e in block), scope)
                    if word is not None:
                        extended[prefix+(side,)] = word
            words = extended
            # Every feasible prefix agrees with an evaluation in any one contributing domain.
            if width_cap is None and len(words) > len(scope).bit_length():
                raise ValueError("too many feasible prefixes for a complete folded scope")
        relations.append((indices, words))
    return banks, relations


def select_word(supports, width_cap):
    banks, relations = selector_relations(supports, width_cap)
    clauses = [clause for indices, words in relations
               for clause in minimal_clauses(tuple(j+1 for j in indices), words)]
    n = len(banks)
    if all(len(row) <= 2 for row in clauses):
        selection = binary_word(n, clauses)
        mode = "binary"
    else:
        gauge = binary_word(n, [pair for row in clauses for pair in combinations(row, 2)])
        if gauge is None:
            raise ValueError("the recovered selector system has no common Horn renaming")
        renamed = [tuple(-v if gauge[abs(v)-1] else v for v in row) for row in clauses]
        result = horn_word(n, renamed)
        selection = None if result is None else [x ^ y for x, y in zip(result, gauge)]
        mode = "Horn"
    if selection is None:
        raise ValueError("the recovered selector formula is unsatisfiable")
    word = {}
    for indices, words in relations:
        word.update(words[tuple(selection[i] for i in indices)])
    return word, selection, mode


def extend_bridges(stars, word):
    """Fill every discarded bridge with odd literal rows, including stars whose banks exchanged."""
    bridges = [star for star in stars if any(abs(v) not in word for arm in star for e in arm for v in e)]
    names = sorted({abs(v) for star in bridges for arm in star for e in arm for v in e})
    index = {v: j for j, v in enumerate(names)}
    rows = [(1 << index[v], word[v]) for v in names if v in word]
    for p, star in enumerate(bridges, len(names)):
        for side, arm in enumerate(star):
            for a, b in arm:
                rows.append(((1 << p) ^ (1 << index[abs(a)]) ^ (1 << index[abs(b)]),
                             1 ^ side ^ (a < 0) ^ (b < 0)))
    solution = linear_solve(rows)
    if solution is None:
        raise ValueError("the discarded stars do not admit the promised odd extension")
    return word | {v: (solution >> j) & 1 for v, j in index.items()}


@dataclass
class NativeQueryBanks:
    printed: tuple
    clauses: list
    decorated: bool
    mapping: dict
    pauli: object
    indices: object
    supports: dict

    @classmethod
    def read(cls, printed, anchor_size=5, *, mixed_means=False, support_only=False):
        printed = tuple(tuple(row) for row in printed)
        clauses, decorated, mapping = recover_printed_junctions(printed)
        pauli = recover(clauses)
        indices = remove_indices(pauli.weights)
        observed = ObservedBanks.from_signed_stars(indices.weights)
        if support_only:
            return cls(printed, clauses, decorated, mapping, pauli, indices, observed.identify_supports(anchor_size))
        return cls(printed, clauses, decorated, mapping, pauli, indices,
                   observed.identify(anchor_size, mixed_means=mixed_means))

    def lift_with_loss(self, raw):
        indexed = {v: raw[abs(w)] ^ (w < 0) for v, w in self.indices.signed_name.items()}
        fine = self.pauli.lift(extend_bridges(self.pauli.weights, indexed))
        lost = ordinary_loss(self.clauses, fine)
        return _physical_word(self.printed, self.clauses, self.decorated, self.mapping, fine, lost), lost

    def lift(self, raw):
        word, lost = self.lift_with_loss(raw)
        if lost:
            raise ArithmeticError("the selected evaluations did not give a perfect native word")
        return word


def native_selector_word(printed, anchor_size=5, repeated=False):
    source = NativeQueryBanks.read(printed, anchor_size)
    if repeated:
        from witness_consistency_on_repeated_folded_scopes import repeated_word
        _, relations = selector_relations(source.supports)
        raw, mode = repeated_word(relations)
    else:
        raw, _, mode = select_word(source.supports, len(source.clauses).bit_length()+2)
    return source.lift(raw), mode
