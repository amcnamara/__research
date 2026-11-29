"""Print only the optional edge tests after coloring each fixed path by one bit."""

from collections import defaultdict
from fractions import Fraction
from functools import cache
from itertools import product
from math import comb, prod

from clause_loss_over_regular_permission_completions import ClauseCompletions
from parity_scores_at_five_row_junctions import thermal_table
from perfect_fano_winding import exact_choice
from regular_completions_on_half_clique_permissions import factor_cycles
from winding_at_signed_five_row_junctions import complete_source_word


class SwitchWireColors:
    def __init__(self, graph):
        self.graph = graph
        self.mode_names = {name: i for i, name in enumerate(graph.switches, 1)}
        neighbors = defaultdict(list)
        for a, b in graph.forced:
            neighbors[a].append(b)
            neighbors[b].append(a)
        self.ends = {}
        self.sites = len(self.mode_names)
        for start in range(graph.terminals):
            if start in self.ends:
                continue
            self.sites += 1
            previous, current = start, neighbors[start][0]
            length = 1
            while current >= graph.terminals:
                following, = (v for v in neighbors[current] if v != previous)
                previous, current = current, following
                length += 1
            self.ends[start] = (self.sites, 0)
            self.ends[current] = (self.sites, length % 2)
        self.rows = []
        for name, (left, right) in graph.switches.items():
            mode = self.mode_names[name]
            for i, a in enumerate(left):
                u, p = self.ends[a]
                for delta in (0, 1):
                    v, q = self.ends[right[(i + delta) % len(right)]]
                    if u == v:
                        raise ValueError("the comparison needs two distinct fixed paths")
                    for equal_color in (0, 1):
                        self.rows.append((-mode if delta else mode,
                                          -u if equal_color ^ p else u,
                                          -v if equal_color ^ q else v))

    def rings(self, settings):
        """Order the selected wire comparisons on each cycle of the literal graph."""
        result = []
        for ring in factor_cycles(self.graph.n, self.graph.factor(settings)):
            edges = []
            for a, b in zip(ring, ring[1:] + ring[:1], strict=True):
                if a < self.graph.terminals and b < self.graph.terminals:
                    u, p = self.ends[a]
                    v, q = self.ends[b]
                    edges.append((u, v, 1 ^ p ^ q))
            assert all(e[1] == f[0] for e, f in zip(edges, edges[1:] + edges[:1]))
            result.append((len(ring) % 2, tuple(edges)))
        return result

    def color_word(self, settings, *, activity=None, rng=None):
        """Construct a minimum coloring, or draw colors with a specified raw activity."""
        result = {mode: int(bool(settings.get(name))) for name, mode in self.mode_names.items()}
        for parity, edges in self.rings(settings):
            if activity is None:
                mismatches = [parity] + [0] * (len(edges) - 1)
                color = 0
            else:
                mismatches = sample_mismatches(len(edges), parity, activity, rng)
                color = rng.randrange(2)
            initial = color
            for (u, _, desired), error in zip(edges, mismatches, strict=True):
                result[u] = color
                color ^= desired ^ error
            assert color == initial
        assert len(result) == self.sites
        return result

    def error_counts(self, word):
        errors = [0, 0]
        for name, (left, right) in self.graph.switches.items():
            mode = word[self.mode_names[name]]
            for i, a in enumerate(left):
                u, p = self.ends[a]
                for delta in (0, 1):
                    v, q = self.ends[right[(i + delta) % len(right)]]
                    errors[mode ^ delta] += (word[u] ^ p) == (word[v] ^ q)
        return tuple(errors)

    def raw_partition(self, settings, activity):
        return prod(cycle_weight(len(edges), parity, activity)
                    for parity, edges in self.rings(settings))

    def decorated_draw(self, settings, t, rng, *, anchor=None):
        """Draw the entire decorated native word conditional on all switch choices."""
        active, inactive = native_activities(True, t)
        assert inactive == 1
        colors = self.color_word(settings, activity=active, rng=rng)
        return complete_source_word(self.rows, True, t, colors, rng, anchor=anchor)


class WireColors(SwitchWireColors):
    def __init__(self, original):
        original = tuple(tuple(row) for row in original)
        if any(len(set(map(abs, row))) != 3 for row in original):
            raise ValueError("the three sites of each original clause must be distinct")
        super().__init__(ClauseCompletions(original))

    def decorated_draw_given_original(self, original, t, rng, *, anchor=None):
        """Draw also the mergers, conditional only on the named original variables."""
        names = {v[1] for v in self.mode_names if v[0] == "variable"}
        if set(original) != names or any(b not in (0, 1) for b in original.values()):
            raise ValueError("supply every original variable as a bit")
        activity, _ = native_activities(True, t)
        settings = {("variable", v): b for v, b in original.items()}
        for g, row in enumerate(self.graph.rows):
            truth = tuple(original[abs(v)] ^ (v < 0) for v in row)
            options = tuple(product((0, 1), repeat=3))
            masses = [prod(cycle_weight(n, p, activity) for n, p in local_rings(truth, m))
                      for m in options]
            if not any(masses):
                raise ValueError("zero conditional mass for the supplied original assignment")
            mergers = exact_choice(options, masses, rng)
            settings.update({("merge", g, i): b for i, b in enumerate(mergers)})
        return self.decorated_draw(settings, t, rng, anchor=anchor)


def cycle_weight(length, parity, activity):
    return (1 + activity)**length + (-1)**parity * (1 - activity)**length


def sample_mismatches(length, parity, activity, rng):
    y = Fraction(activity)
    if y < 0 or (y == 0 and parity):
        raise ValueError("the conditional weights must be nonnegative with positive sum")
    # Each entry is the total mass of subsets with the specified parity.
    suffix = [(Fraction(1), Fraction(0))]
    for _ in range(length):
        even, odd = suffix[-1]
        suffix.append((even + y*odd, odd + y*even))
    errors = []
    for remaining in reversed(range(length)):
        mass = suffix[remaining]
        error = exact_choice((0, 1), (mass[parity], y*mass[parity ^ 1]), rng)
        errors.append(error)
        parity ^= error
    assert parity == 0
    return errors


def native_activities(decorated, t):
    h0, h1, h2, h3 = thermal_table(decorated, t)
    return h0*h2/h1**2, h1*h3/h2**2


@cache
def local_rings(truth, mergers):
    cell = WireColors([(1, 2, 3)])
    settings = {("variable", i+1): b for i, b in enumerate(truth)}
    settings.update({("merge", 0, i): b for i, b in enumerate(mergers)})
    return tuple((len(edges), parity) for parity, edges in cell.rings(settings))


@cache
def clause_polynomial(truth):
    """Count the 2^27 local merger/color words by their literal sparse loss."""
    total = [0]*25
    for mergers in product((0, 1), repeat=3):
        coefficients = [1]
        for n, parity in local_rings(truth, mergers):
            following = [0] * (len(coefficients) + n)
            for j in range(parity, n+1, 2):
                count = 2 * comb(n, j)
                for i, value in enumerate(coefficients):
                    following[i+j] += count*value
            coefficients = following
        for i, value in enumerate(coefficients):
            total[i] += value
    return tuple(total)
