"""Learn a uniform list on a dense two-component pivot core and complete a received word."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from math import ceil

import networkx as nx

from coupling_uniform_words_on_exterior_components import local_corner, minimum_uniform_atoms
from descending_crossed_pairs_on_the_named_exterior import FOUR_SITE, integer_minimum
from high_girth_tables_for_balanced_pivot_sources import optimal_word
from packing_extreme_pivot_profiles import H0
from recovering_signed_five_row_paths import recover_printed_junctions
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word
from small_components_of_the_balanced_exterior import ExteriorComponents


def in_corner(mask, value):
    return (mask >> value) & 1


class DenseCorners:
    """A complete rectangular array of pairs of predicates on local words."""
    def __init__(self, left_sizes, right_sizes, entries):
        self.left_sizes = tuple(left_sizes)
        self.right_sizes = tuple(right_sizes)
        self.sizes = self.left_sizes + self.right_sizes
        self.n, self.m = len(left_sizes), len(right_sizes)
        self.entries = tuple(tuple(row) for row in entries)
        if not self.n or not self.m or any(q < 1 or q & (q-1) for q in self.sizes):
            raise ValueError("nonempty shores with power-of-two word alphabets are required")
        if len(self.entries) != self.n or any(len(row) != self.m for row in self.entries):
            raise ValueError("one predicate pair per left/right address is required")
        for i, row in enumerate(self.entries):
            for j, (a, b) in enumerate(row):
                if not 0 <= a < 1 << self.left_sizes[i] or not 0 <= b < 1 << self.right_sizes[j]:
                    raise ValueError("a predicate contains a word outside the local alphabet")

    def cost(self, word):
        return sum(in_corner(a, word[i]) * in_corner(b, word[self.n+j])
                   for i, row in enumerate(self.entries) for j, (a, b) in enumerate(row))

    def joint_mass(self, states):
        return Fraction(sum(self.cost(w) for w in states), len(states)*self.n*self.m)

    def best_response(self, tariffs, scale, sample):
        """Guess the observed left values, optimize every right value, then rescore both shores."""
        if not sample or any(i < 0 or i >= self.n for i in sample):
            raise ValueError("a nonempty left index sample is required")
        counts = Counter(sample)
        anchors = sorted(counts)
        best = None
        for guess in product(*(range(self.left_sizes[i]) for i in anchors)):
            rights = []
            for j, size in enumerate(self.right_sizes):
                terms = [(self.entries[i][j][1], counts[i]) for i, value in zip(anchors, guess)
                         if in_corner(self.entries[i][j][0], value)]
                prices = [len(sample)*tariffs[self.n+j][y] +
                          scale*sum(w*in_corner(b, y) for b, w in terms) for y in range(size)]
                rights.append(prices.index(min(prices)))
            lefts = []
            total = self.n * sum(tariffs[self.n+j][y] for j, y in enumerate(rights))
            for i, size in enumerate(self.left_sizes):
                masks = [a for (a, b), y in zip(self.entries[i], rights) if in_corner(b, y)]
                prices = [self.m*tariffs[i][x] + scale*sum(in_corner(a, x) for a in masks)
                          for x in range(size)]
                lefts.append(prices.index(min(prices)))
                total += min(prices)
            if best is None or total < best[0]:
                best = total, tuple(lefts + rights)
        return best[1]

    def balance(self, words):
        """Change exactly T times the empirical total variation at each coordinate."""
        states = [list(word) for word in words]
        total = len(states)
        if not total or any(total % q for q in self.sizes):
            raise ValueError("the list length must be divisible by each alphabet size")
        changes = []
        for c, size in enumerate(self.sizes):
            quota = total // size
            kept = [0]*size
            excess = []
            for i, word in enumerate(states):
                x = word[c]
                if kept[x] < quota:
                    kept[x] += 1
                else:
                    excess.append(i)
            missing = (x for x in range(size) for _ in range(quota-kept[x]))
            for i, x in zip(excess, missing, strict=True):
                states[i][c] = x
            changes.append(len(excess))
        return tuple(map(tuple, states)), changes

    def learn(self, epsilon, rng):
        """Fixed-accuracy theorem. Uses bounded random bits and returns exact local histograms."""
        epsilon = Fraction(epsilon)
        if not 0 < epsilon <= 1:
            raise ValueError("accuracy must be in (0,1]")
        q = max(self.sizes)
        width = ceil(16/epsilon)
        rate_denominator = 1 << (width-1).bit_length()
        count = q*rate_denominator**2
        sample_size = ceil(512*q.bit_length()/epsilon**2)
        bits = ceil(64*self.n/epsilon).bit_length()
        scale = q*rate_denominator
        tariffs = [[0]*size for size in self.sizes]
        words = []
        for _ in range(count):
            if self.n <= sample_size:
                sample = range(self.n)
            else:
                sample = [self.n*rng.getrandbits(bits) >> bits for _ in range(sample_size)]
            word = self.best_response(tariffs, scale, sample)
            words.append(word)
            for c, size in enumerate(self.sizes):
                for x in range(size):
                    step = q*int(x == word[c]) - q//size
                    tariffs[c][x] = min(scale, max(0, tariffs[c][x]+step))
        return self.balance(words)[0]

    def refine(self, states, sweeps):
        """Maintain exact frequencies while minimizing over one component's full list at a time."""
        states = [list(t) for t in states]
        if not states or any(Counter(w[c] for w in states) != dict.fromkeys(range(q), len(states)//q)
                             for c, q in enumerate(self.sizes)):
            raise ValueError("the initial list must have exactly uniform complete marginals")
        for _ in range(sweeps):
            old = sum(self.cost(t) for t in states)
            for c, size in enumerate(self.sizes):
                matrix = []
                for w in states:
                    if c < self.n:
                        predicates = [a for j, (a, b) in enumerate(self.entries[c])
                                      if in_corner(b, w[self.n+j])]
                    else:
                        j = c - self.n
                        predicates = [row[j][1] for i, row in enumerate(self.entries)
                                      if in_corner(row[j][0], w[i])]
                    matrix.append([sum(in_corner(a, x) for a in predicates) for x in range(size)])
                for t, x in minimum_uniform_atoms(matrix):
                    states[t][c] = x
            new = sum(self.cost(t) for t in states)
            if new > old:
                raise ArithmeticError("exact marginal update increased the cost")
            if new == old:
                break
        return tuple(map(tuple, states))


class SingleContactSource:
    def __init__(self, rows, size_constant=3):
        self.model = ExteriorComponents(rows)
        index = defaultdict(dict)
        for c, part in self.model.by_component.items():
            for row in part:
                p = abs(row[0])
                if c in index[p]:
                    raise ValueError("a pivot visits an exterior component twice")
                index[p][c] = row
        larger = {c for c, sites in self.model.sites.items() if len(sites) > 2}
        if not index:
            raise ValueError("a nonempty dense pivot core is required")
        first_contacts = next(iter(index.values()))
        core = (set(self.model.sites)-larger if len(first_contacts.keys() & larger) == 28
                else larger)
        graph = nx.Graph()
        for p, contacts in index.items():
            pair = sorted(contacts.keys() & core)
            if len(pair) != 2:
                raise ValueError("two observable core components are needed at each pivot")
            c, d = pair
            if graph.has_edge(c, d) or contacts[c][0]*contacts[d][0] >= 0:
                raise ValueError("core pairs must occur once, with opposite pivot polarities")
            graph.add_edge(c, d, pivot=p)
        if not core or not nx.is_connected(graph) or not nx.is_bipartite(graph):
            raise ValueError("the observed core graph must be connected and bipartite")
        sides = sorted((tuple(sorted(side)) for side in nx.bipartite.sets(graph)), key=lambda t: (len(t), t))
        left, right = sides
        if graph.number_of_edges() != len(left)*len(right):
            raise ValueError("the two core shores must have a complete set of contacts")
        self.core = left + right
        if size_constant < 1 or max(len(self.model.sites[c])**2 for c in core) > (
                size_constant**2 * len(self.model.rows).bit_length()):
            raise ValueError("the core alphabet exceeds the fixed compact-size budget")
        sizes = {c: 1 << len(self.model.sites[c]) for c in core}
        order = {c: {v: i for i, v in enumerate(self.model.sites[c])} for c in core}
        def predicate(c, p):
            mask, offset = local_corner(order[c], index[p][c])
            return sum(1 << x for x in range(sizes[c]) if x & mask == offset)
        terms = []
        for c in left:
            line = []
            for d in right:
                p = graph[c][d]["pivot"]
                line.append((predicate(c, p), predicate(d, p)))
            terms.append(line)
        self.game = DenseCorners([sizes[c] for c in left], [sizes[d] for d in right], terms)
        self.index = index

    def mean(self, states):
        for c, q in enumerate(self.game.sizes):
            counts = Counter(word[c] for word in states)
            if len(states) % q or counts != dict.fromkeys(range(q), len(states)//q):
                raise ValueError("each complete word must occur equally often at every component")
        return H0 - FOUR_SITE + 16*FOUR_SITE*self.game.joint_mass(states)

    def complete(self, states):
        mean = self.mean(states)
        tie = 480*FOUR_SITE
        def core_cost(w):
            one = two = 0
            for i, row in enumerate(self.game.entries):
                for j, (a, b) in enumerate(row):
                    x = in_corner(a, w[i])
                    y = in_corner(b, w[self.game.n+j])
                    one += x+y
                    two += x*y
            return (1-tie)*one/2 + tie*two
        best = min(states, key=core_cost)
        fixed = {v: (x >> j) & 1 for c, x in zip(self.core, best)
                 for j, v in enumerate(self.model.sites[c])}
        affected = defaultdict(set)
        for p, a, b in self.model.rows:
            for v in (abs(a), abs(b)):
                if v not in fixed:
                    affected[v].add(abs(p))
        def price(p):
            banks = [[], []]
            for signed, a, b in self.index[p].values():
                rate = 4
                for v in (a, b):
                    if abs(v) not in fixed:
                        rate //= 2
                    elif fixed[abs(v)] != (v < 0):
                        rate = 0
                banks[signed < 0].append(rate)
            return integer_minimum(tuple(sorted(banks[0])), tuple(sorted(banks[1])))
        if sum(map(price, self.index)) > 4**30*mean*len(self.model.rows):
            raise ArithmeticError("the chosen core word exceeds the balanced-list mean")
        for v, touched in sorted(affected.items()):
            fixed[v] = 0
            zero = sum(map(price, touched))
            fixed[v] = 1
            one = sum(map(price, touched))
            fixed[v] = int(one < zero)
        raw = optimal_word(self.model.rows, fixed)
        score = sum(all(raw[abs(v)] == (v < 0) for v in row) for row in self.model.rows)
        if score*4**30 != sum(map(price, self.index)) or score > mean*len(self.model.rows):
            raise ArithmeticError("the literal word disagrees with its certified price")
        return score, raw

    def certified_list(self, epsilon, rng, sweeps=4):
        q = max(self.game.sizes)
        initial = list(zip(*(list(range(size))*(q//size) for size in self.game.sizes)))
        candidate = self.game.refine(initial, sweeps)
        if self.mean(candidate) < Fraction(3, 32):
            return candidate
        return self.game.learn(epsilon, rng)


def physical_list_word(printed, epsilon, rng):
    printed = tuple(map(tuple, printed))
    rows, decorated, mapping = recover_printed_junctions(printed)
    source = SingleContactSource(rows)
    states = source.certified_list(epsilon, rng)
    score, raw = source.complete(states)
    return score, _physical_word(printed, rows, decorated, mapping, raw, score), source.mean(states)
