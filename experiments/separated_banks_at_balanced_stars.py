"""Place entire signed stars while separating pairs of exterior banks and short ordinary paths."""

from collections import Counter, defaultdict
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations, product
from math import ceil, comb, isqrt

import networkx as nx

from high_girth_tables_for_balanced_pivot_sources import demand_price
from small_components_of_the_balanced_exterior import disclose_roles
from whole_component_pivot_laws import model_from_rows


def ordered_stars(model):
    stars = defaultdict(list)
    for c, rows in model.by_component.items():
        for p, a, b in rows:
            stars[abs(p)].append((c, p, a, b))
    return {p: tuple(sorted(rows, key=lambda row: row[1] < 0)) for p, rows in stars.items()}


def local_behaviors(samples, banks, copies):
    """All possible empirical critical indicators and true probabilities for one signed row."""
    choices = range(1 << (banks*copies))
    profiles = set()
    chunk = (1 << copies)-1
    for left, right in product(choices, repeat=2):
        empirical = sum(1 << t for t, (a, j, k) in enumerate(samples)
                        if (left >> (a*copies+j)) & (right >> (a*copies+k)) & 1)
        count = sum(((left >> (a*copies)) & chunk).bit_count()*((right >> (a*copies)) & chunk).bit_count()
                    for a in range(banks))
        profiles.add((empirical, Fraction(count, banks*copies**2)))
    return profiles


def star_error(table, banks, copies, stop_above=None):
    """Maximum error in failed clauses per pivot, over all raw assignments to this star's copies."""
    if not table or not table[0] or len(table[0]) % 2:
        raise ValueError("a nonempty table of balanced stars is needed")
    half = len(table[0])//2
    by_slot = [local_behaviors(column, banks, copies) for column in zip(*table, strict=True)]
    worst = Fraction()
    for choices in product(*by_slot):
        masks, rates = zip(*choices, strict=True)
        empirical = 0
        for t in range(len(table)):
            positive = sum((mask >> t) & 1 for mask in masks[:half])
            negative = sum((mask >> t) & 1 for mask in masks[half:])
            empirical += min(positive, negative)
        error = abs(Fraction(empirical, len(table))-demand_price(rates))
        worst = max(worst, error)
        if stop_above is not None and worst > stop_above:
            break
    return worst


@dataclass(frozen=True)
class PlacementBounds:
    degree: int
    distance: int
    factor_distance: int = 0


class BankPlacement:
    def __init__(self, model, banks, copies):
        if banks < 1 or copies < 1:
            raise ValueError("positive numbers of banks and internal copies are needed")
        self.model, self.banks, self.copies = model, banks, copies
        self.stars = ordered_stars(model)
        self.incidence = nx.Graph()
        self.bank_incidence = nx.Graph()
        self.used_pairs = set()
        self.rows = []
        self.first_pivot = 1+max(v for sites in model.sites.values() for v in sites)*banks*copies
        self.pivot_count = 0

    def site(self, lit, bank, index):
        name = 1+((abs(lit)-1)*self.banks+bank)*self.copies+index
        return name if lit > 0 else -name

    def entries(self, p, sample):
        entries = []
        for (component, sign, a, b), (bank, j, k) in zip(self.stars[p], sample, strict=True):
            if not (0 <= bank < self.banks and 0 <= j < self.copies and 0 <= k < self.copies):
                raise ValueError("copy selection outside the allocated bank")
            entries.append(((component, bank), sign > 0, self.site(a, bank, j), self.site(b, bank, k)))
        return entries

    def rejection(self, entries, bounds):
        labels = [label for label, _, _, _ in entries]
        if any(frozenset(pair) in self.used_pairs for pair in combinations(labels, 2)):
            return "repeated bank pair"
        if bounds.factor_distance:
            present_banks = [label for label in labels if label in self.bank_incidence]
            for i, label in enumerate(present_banks):
                ball = nx.single_source_shortest_path_length(self.bank_incidence, label, cutoff=bounds.factor_distance)
                if any(other in ball for other in present_banks[i+1:]):
                    return "short component path"
        sites = [abs(v) for _, _, a, b in entries for v in (a, b)]
        present = [v for v in sites if v in self.incidence]
        if any(self.incidence.degree[v] >= bounds.degree for v in present):
            return "saturated exterior"
        for j, v in enumerate(present):
            ball = nx.single_source_shortest_path_length(self.incidence, v, cutoff=bounds.distance)
            if any(u in ball for u in present[j+1:]):
                return "short ordinary path"
        return None

    def add(self, entries):
        labels = [label for label, _, _, _ in entries]
        self.used_pairs.update(frozenset(pair) for pair in combinations(labels, 2))
        pivot = self.first_pivot+self.pivot_count
        self.pivot_count += 1
        self.bank_incidence.add_edges_from((pivot, label) for label in labels)
        for _, positive, a, b in entries:
            self.rows.append((pivot if positive else -pivot, a, b))
            clause = -len(self.rows)
            self.incidence.add_edges_from((clause, site) for site in (pivot, abs(a), abs(b)))

    def remove_last(self, entries):
        """Undo one trial pivot without touching the layout selected for previous stars."""
        pivot = self.first_pivot+self.pivot_count-1
        for _, _, a, b in reversed(entries):
            self.incidence.remove_node(-len(self.rows))
            self.rows.pop()
            for v in (abs(a), abs(b)):
                if self.incidence.degree[v] == 0:
                    self.incidence.remove_node(v)
        self.incidence.remove_node(pivot)
        self.pivot_count -= 1
        labels = [label for label, _, _, _ in entries]
        self.bank_incidence.remove_node(pivot)
        self.bank_incidence.remove_nodes_from([v for v in labels if self.bank_incidence.degree[v] == 0])
        self.used_pairs.difference_update(frozenset(pair) for pair in combinations(labels, 2))

    def select(self, p, candidates, keep, bounds, tolerance=None):
        """Keep the first legal tuples. Roll the trial back if its cardinality or price fails."""
        accepted, placed = [], []
        reasons = Counter()
        for sample in candidates:
            entries = self.entries(p, sample)
            reason = self.rejection(entries, bounds)
            if reason:
                reasons[reason] += 1
                continue
            self.add(entries)
            accepted.append(sample)
            placed.append(entries)
            if len(accepted) == keep:
                break
        if len(accepted) == keep and (tolerance is None or
                star_error(accepted, self.banks, self.copies, tolerance) <= tolerance):
            return tuple(accepted), reasons
        for entries in reversed(placed):
            self.remove_last(entries)
        return None, reasons

    def find(self, p, count, keep, bounds, tolerance):
        """Bounded deterministic enumeration. A template exists at the scales proved in the note."""
        if not 1 <= keep <= count:
            raise ValueError("the retained size must be between one and the candidate count")
        slots = product(range(self.banks), range(self.copies), range(self.copies))
        # One star has fixed arity; this alphabet has polynomial size at the registered scales.
        alphabet = tuple(product(slots, repeat=len(self.stars[p])))
        for table in product(alphabet, repeat=count):
            accepted, _ = self.select(p, table, keep, bounds, tolerance)
            if accepted is not None:
                return accepted
        raise ValueError("no certified table exists at these parameters")

    def connected_rows(self):
        """Use two distinct fresh-leaf rows per joining pivot, then disclose the degree roles."""
        rows = list(self.rows)
        if not rows:
            raise ValueError("a populated layout is needed")
        ext = {abs(v) for _, a, b in rows for v in (a, b)}
        roots = sorted(min(part & ext) for part in nx.connected_components(self.incidence))
        fresh = max(abs(v) for row in rows for v in row)+1
        for u, v in zip(roots, roots[1:]):
            p = fresh
            fresh += 1
            for slot in range(2*self.model.half):
                if slot < 2:
                    a = (u, v)[slot]
                else:
                    a = fresh
                    fresh += 1
                rows.append((p if slot < self.model.half else -p, a, fresh))
                fresh += 1
        return disclose_roles(rows, self.model.half)


def certified_scales(row_count_bits, half, site_degree, component_degree, removed, *, copy_root=8, minimum_copies=1):
    """Explicit parameters for every per-star existence check, including small-size floors."""
    removed = Fraction(removed)
    if min(row_count_bits, half, site_degree, component_degree, copy_root, minimum_copies) < 1 or not 0 < removed <= Fraction(1, 4):
        raise ValueError("positive sizes and a deletion fraction at most one quarter are needed")
    T = ceil((4*half+2)/removed**2)
    max_degree = ceil(16*(4*half)*site_degree*T/removed)
    base = 2+max(3, 2*half, max_degree)
    def ceiling_root(power):
        if power == 2:
            root = isqrt(row_count_bits)
            return root+int(root**2 < row_count_bits)
        if power >= row_count_bits.bit_length():
            return 1 if row_count_bits == 1 else 2
        lo, hi = 1, 1 << ((row_count_bits.bit_length()+power-1)//power)
        while lo < hi:
            mid = (lo+hi)//2
            if mid**power < row_count_bits:
                lo = mid+1
            else:
                hi = mid
        return lo
    copies = max(minimum_copies, ceiling_root(copy_root), base**20, ceil(16*comb(4*half, 2)*base/removed)**2)
    banks = max(ceiling_root(2), ceil(16*comb(2*half, 2)*component_degree*T*copies/removed))
    radius = 0
    while base**(4*(radius+1)) <= copies:
        radius += 1
    count = T*banks*copies
    keep = count-ceil(removed*count)
    return banks, copies, count, keep, PlacementBounds(max_degree, radius)


def compile_separated_banks(rows, half=15, removed=Fraction(1, 32768)):
    """The deterministic reduction on the bounded-degree compact source; retain its decoding layout."""
    model = model_from_rows(rows, half)
    degree = Counter(abs(v) for _, a, b in model.rows for v in (a, b))
    banks, copies, count, keep, bounds = certified_scales(
        len(model.rows).bit_length(), half, max(degree.values()), max(map(len, model.by_component.values())), removed)
    layout = BankPlacement(model, banks, copies)
    for p in sorted(layout.stars):
        layout.find(p, count, keep, bounds, 4*half*removed)
    return layout, layout.connected_rows()
