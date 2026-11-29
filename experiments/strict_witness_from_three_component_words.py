"""Select one of three supplied, named exterior words and score the original input."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import prod

from certified_moment_bounds_for_edited_ordinary_clauses import optimize_moments
from conditioned_hyperplane_for_corrupted_ordinary_clauses import anchored_vectors, conditioned_gram
from gaussian_witnesses_on_signed_ordinary_triples import loss
from high_girth_tables_for_balanced_pivot_sources import optimal_word
from mixed_nae_rounding_at_the_original_clause_cutoff import (
    GaussianQuantiles, conditional_mixed_word, feasible_vectors, rounded_word, tri_bad_interval,
)
from reconciling_local_words_at_balanced_pivots import critical_rows
from recovering_signed_five_row_paths import recover_printed_junctions
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word
from small_components_of_the_balanced_exterior import ExteriorComponents


def row_clauses(p, u, v, bad, doubled):
    """The two flags encode doubled at u=0 and the other two labels at u=1."""
    others = [label for label in range(3) if label != doubled]
    if not bad:
        return ()
    if len(bad) == 3:
        return ((p,),)
    if len(bad) == 1:
        label, = bad
        if label == doubled:
            return ((p, u),)
        return ((p, -u, v if label == others[0] else -v),)
    safe, = set(range(3)) - bad
    if safe == doubled:
        return ((p, -u),)
    return ((p, u), (p, -u, v if safe == others[1] else -v))


def unit_reduction(rows):
    pins = {}
    while True:
        units = {row[0] for row in rows if len(row) == 1}
        if not units:
            return rows, pins
        if any(-v in units for v in units):
            return None, pins
        pins.update({abs(v): int(v > 0) for v in units})
        rows = [tuple(v for v in row if -v not in units) for row in rows
                if not any(v in units for v in row)]
        if any(not row for row in rows):
            return None, pins


@lru_cache(maxsize=8192)
def independent_price(fixed, groups):
    """Expected optimized cost at one pivot with independent remaining three-label groups."""
    counts = Counter({fixed: 1})
    for increments in groups:
        updated = Counter()
        for (positive, negative), mass in counts.items():
            for a, b in increments:
                updated[positive+a, negative+b] += mass
        counts = updated
    return F(sum(min(key)*mass for key, mass in counts.items()), 3**len(groups))


class ThreeMenus:
    def __init__(self, model, menus):
        if not model.rows or set(menus) != set(model.sites):
            raise ValueError("supply a nonempty source and a menu on every received component")
        self.model = model
        self.entries = {}
        self.flags = {}
        self.patterns = {}
        self.contacts = defaultdict(dict)
        self.counts = Counter()
        fresh = max(abs(v) for row in model.rows for v in row) + 1
        for c, sites in model.sites.items():
            words = list(dict.fromkeys(tuple(entry) for entry in menus[c]))
            if not 1 <= len(words) <= 3 or any(len(w) != len(sites) or any(b not in (0, 1) for b in w)
                                               for w in words):
                raise ValueError("supply one to three distinct Boolean words in sorted site order")
            words += [words[-1]]*(3-len(words))
            self.entries[c] = tuple(words)
            self.flags[c] = (fresh, fresh+1)
            fresh += 2
            rows = model.by_component[c]
            critical = [critical_rows(rows, dict(zip(sites, word))) for word in words]
            patterns = []
            by_pivot = defaultdict(lambda: [[0, 0] for _ in range(3)])
            for i, (p, _, _) in enumerate(rows):
                bad = frozenset(j for j in range(3) if i in critical[j])
                patterns.append((p, bad))
                self.counts[len(bad)] += 1
                increments = by_pivot[abs(p)]
                for j in bad:
                    increments[j][p < 0] += 1
            self.patterns[c] = patterns
            for p, increments in by_pivot.items():
                self.contacts[p][c] = tuple(map(tuple, increments))
        self.total_critical = sum(j*n for j, n in self.counts.items())

    def named_word(self, labels):
        exterior = {}
        for c, sites in self.model.sites.items():
            exterior.update(zip(sites, self.entries[c][labels[c]]))
        word = optimal_word(self.model.rows, exterior)
        return loss(self.model.rows, word), word

    def conditional_labels(self):
        labels = {}
        for c in self.entries:
            values = [F(0)]*3
            for p in self.model.interaction[c]:
                groups = self.contacts[p]
                known = [increments[labels[d]] for d, increments in groups.items() if d in labels]
                positive = sum(a for a, _ in known)
                negative = sum(b for _, b in known)
                free = tuple(sorted(tuple(sorted(increments)) for d, increments in groups.items()
                                    if d != c and d not in labels))
                for j, (a, b) in enumerate(groups[c]):
                    values[j] += independent_price((positive+a, negative+b), free)
            labels[c] = min(range(3), key=values.__getitem__)
        return labels

    def compile(self, distinguished):
        return [row for c, patterns in self.patterns.items() for p, bad in patterns
                for row in row_clauses(p, *self.flags[c], bad, distinguished[c])]

    def perfect_encoding(self):
        binary = tri_bad_interval(8)[1]
        weights = {1: F(0), 2: binary, 3: F(1, 8)}
        result = {}
        for c, patterns in self.patterns.items():
            masks = Counter(bad for _, bad in patterns)
            def price(j):
                return sum(n*weights[len(row)] for bad, n in masks.items()
                           for row in row_clauses(1, 2, 3, bad, j))
            result[c] = min(range(3), key=price)
        return result

    def read(self, flags, distinguished):
        labels = {}
        for c, (u, v) in self.flags.items():
            d = distinguished[c]
            other = [j for j in range(3) if j != d]
            labels[c] = other[flags.get(v, 0)] if flags.get(u, 0) else d
        return self.named_word(labels)


def moment_objective(rows, names, short_weight=F(439, 500)):
    positions = {v: 1 << i for i, v in enumerate(names)}
    score = Counter()
    for row in rows:
        weight = F(7, 8) if len(row) == 3 else short_weight
        for k in range(1, len(row)+1):
            for subset in combinations(row, k):
                mask = sum(positions[abs(v)] for v in subset)
                score[mask] -= weight*prod(1 if v > 0 else -1 for v in subset)/2**len(row)
    return score


def select_three(instance, *, near=False, precision=F(1, 1 << 23)):
    """Return a verified word in deterministic polynomial time for fixed precision."""
    precision = F(precision)
    if not 0 < precision <= 1:
        raise ValueError("precision must lie in (0,1]")
    size = len(instance.model.rows)
    best = instance.named_word(dict.fromkeys(instance.entries, 0))
    def update(result):
        nonlocal best
        if result[0] < best[0]:
            best = result
        return 32*best[0] < 3*size
    if update(best) or update(instance.named_word(instance.conditional_labels())):
        return best
    if near:
        encodings = ((dict.fromkeys(instance.entries, j), weight)
                     for weight in (F(19, 16), F(439, 500)) for j in range(3))
    else:
        encodings = [(instance.perfect_encoding(), None)]
    for encoding, short_weight in encodings:
        rows = instance.compile(encoding)
        pins = {}
        if not near:
            rows, pins = unit_reduction(rows)
            if rows is None:
                continue
        if not rows:
            update(instance.read(pins, encoding))
            continue
        names = sorted({abs(v) for row in rows for v in row})
        root = names[-1]+1
        if near:
            objective = moment_objective(rows, names, short_weight)
            _, _, moments, _ = optimize_moments(names, objective, size, 3, precision)
            vectors, root = anchored_vectors(names, conditioned_gram(moments, len(names), (), 0), precision)
        else:
            vectors, _ = feasible_vectors([(*row, root) for row in rows], precision)
            if vectors is None:
                continue
        def decoded(bits):
            return instance.read(pins | {v: bits[v] ^ bits[root] for v in names}, encoding)
        n = len(vectors)
        for j in range(n):
            if update(decoded({v: int(row[j] < 0) for v, row in vectors.items()})):
                return best
        for a in range(1 << (n-1).bit_length()):
            normal = [1-2*((a & j).bit_count() % 2) for j in range(n)]
            if update(decoded(rounded_word(vectors, normal))):
                return best
        grid = GaussianQuantiles(256*n/precision)
        atoms = (grid.quantile(i) for i in range(grid.mesh))
        tests = [(*row, root) for row in rows]
        if update(decoded(conditional_mixed_word(vectors, tests, atoms))):
            return best
    return best


def native_three_word(printed, physical_menus, **options):
    """Menus use sorted physical site names and their actual, switched bit values."""
    printed = tuple(map(tuple, printed))
    hints = {site for component in physical_menus for site in component}
    source, decorated, mapping = recover_printed_junctions(printed, source_hints=hints)
    model = ExteriorComponents(source)
    menus = {}
    for c, sites in model.sites.items():
        ordered = tuple(sorted(abs(mapping[v]) for v in sites))
        positions = {site: i for i, site in enumerate(ordered)}
        if ordered not in physical_menus:
            raise ValueError("no menu at the received physical component")
        entries = tuple(physical_menus[ordered])
        if any(len(entry) != len(ordered) for entry in entries):
            raise ValueError("menu word has the wrong physical length")
        menus[c] = [tuple(entry[positions[abs(mapping[v])]] ^ (mapping[v] < 0) for v in sites)
                    for entry in entries]
    if len(menus) != len(physical_menus):
        raise ValueError("unexpected physical component in menus")
    cost, raw = select_three(ThreeMenus(model, menus), **options)
    return cost, _physical_word(printed, source, decorated, mapping, raw, cost)
