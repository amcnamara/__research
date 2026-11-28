"""Greedy whole-clause forests, exact uniform tree draws, and the printed-cycle control."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import prod
from random import Random, SystemRandom

from anchored_independent_center_trap import zero_gauge
from passive_packet_perfect_sample import weighted_index
from seeded_exact_one_ports import Union
from two_block_raw_spin_search import clone, loss


BITS = (0, 1)


def greedy_forest(rows, order):
    selected = []
    groups = Union({abs(v) for row in rows for v in row})
    for j in order:
        sites = tuple(abs(v) for v in rows[j])
        if not 1 <= len(sites) <= 3 or 0 in sites or len(set(sites)) != len(sites):
            raise ValueError('expected proper signed clauses of width one to three')
        if len({groups.root(v) for v in sites}) == len(sites):
            for v in sites[1:]:
                groups.merge(sites[0], v)
            selected.append(j)
    return selected


class ForestLaw:
    """Uniform full word satisfying a supplied incidence forest, including isolated sites."""

    def __init__(self, sites, rows, *, tables=None):
        self.sites = sites
        if tables is not None and len(tables) != len(rows):
            raise ValueError('one allowed-assignment table per scope required')
        graph = [[] for _ in range(sites+len(rows))]
        for j, row in enumerate(rows, sites):
            for literal in row:
                v = abs(literal)-1
                if v < 0 or v >= sites:
                    raise ValueError('clause site outside the word')
                graph[v].append(j)
                graph[j].append(v)
        parent = [None]*len(graph)
        self.order, self.roots = [], []
        for root in range(sites):
            if parent[root] is not None:
                continue
            self.roots.append(root)
            parent[root] = root
            stack = [root]
            while stack:
                v = stack.pop()
                self.order.append(v)
                for w in graph[v]:
                    if w == parent[v]:
                        continue
                    if parent[w] is not None:
                        raise ValueError('the supplied incidence graph contains a cycle')
                    parent[w] = v
                    stack.append(w)
        self.messages, self.options = {}, {}
        for v in reversed(self.order):
            if v < sites:
                children = [w for w in graph[v] if parent[w] == v]
                self.messages[v] = tuple(prod(self.messages[w][b] for w in children) for b in BITS)
                continue
            root = parent[v]
            row = rows[v-sites]
            children = [w for w in graph[v] if w != root]
            values = tuple(product(BITS, repeat=len(children)))
            counts = []
            for root_value in BITS:
                weights = []
                for vals in values:
                    pins = dict(zip(children, vals))
                    pins[root] = root_value
                    if tables is None:
                        good = any(pins[abs(lit)-1] == (lit > 0) for lit in row)
                    else:
                        good = tuple(pins[abs(lit)-1] for lit in row) in tables[v-sites]
                    weights.append(prod(self.messages[w][b] for w, b in zip(children, vals)) if good else 0)
                self.options[v, root_value] = (children, values, weights)
                counts.append(sum(weights))
            self.messages[v] = tuple(counts)
        self.parent = parent
        self.count = prod(sum(self.messages[v]) for v in self.roots)

    def sample(self, rng):
        if not self.count:
            raise ValueError('the forest has no satisfying assignment')
        word = [0]*self.sites
        for root in self.roots:
            word[root] = weighted_index(self.messages[root], rng)
        for v in self.order:
            if v >= self.sites:
                children, values, weights = self.options[v, word[self.parent[v]]]
                vals = values[weighted_index(weights, rng)]
                for w, b in zip(children, vals):
                    word[w] = b
        return tuple(word)

    def draw_probability(self, word):
        """Product of the random-choice probabilities along this specific word."""
        p = F(1)
        for root in self.roots:
            p *= F(self.messages[root][word[root]], sum(self.messages[root]))
        for v in self.order:
            if v >= self.sites and p:
                children, values, weights = self.options[v, word[self.parent[v]]]
                index = values.index(tuple(word[w] for w in children))
                p *= F(weights[index], sum(weights))
        return p


def forest_proposal(rows, rng=None):
    rng = SystemRandom() if rng is None else rng
    order = list(range(len(rows)))
    rng.shuffle(order)
    chosen = greedy_forest(rows, order)
    law = ForestLaw(max(abs(v) for row in rows for v in row), [rows[j] for j in chosen])
    return chosen, law.sample(rng)


def cycle_image(k, degree_eight=False):
    if k < 2:
        raise ValueError('at least two cycle sites required')
    base = []
    for i in range(1, k+1):
        j = 1+i%k
        base.extend(((-i, j), (i, -j)))
    if degree_eight:
        base.extend(((k+1,), (k+1, 1)))
    return padded_image(base)


def padded_image(base):
    """Replace occurrences and print all signs on the private padding of every short row."""
    work, consistency, fibers = clone(base)
    binary_and_unary = work+consistency
    next_site = sum(map(len, base))+1
    printed, packet_ids = [], []
    for j, row in enumerate(binary_and_unary):
        padding = list(range(next_site, next_site+3-len(row)))
        next_site += len(padding)
        for signs in product((-1, 1), repeat=len(padding)):
            printed.append(row+tuple(b*v for b, v in zip(signs, padding)))
            packet_ids.append(j)
    return printed, binary_and_unary, packet_ids, fibers


def complementary_witness(rows):
    """Collapse complete sign packets at printed scopes, then solve the resulting 2-SAT."""
    by_scope = defaultdict(set)
    n = max(abs(v) for row in rows for v in row)
    for row in rows:
        ordered = sorted(row, key=abs)
        by_scope[tuple(map(abs, ordered))].add(tuple(v > 0 for v in ordered))
    clauses = []
    for scope, patterns in by_scope.items():
        fixed = []
        for v, signs in zip(scope, zip(*patterns)):
            if all(s == signs[0] for s in signs):
                fixed.append(v if signs[0] else -v)
        if len(patterns) != 2**(len(scope)-len(fixed)) or len(fixed) not in (1, 2):
            raise ValueError('scope does not collapse to a unit or binary clause')
        clauses.append(fixed)
    component = implication_components(n, clauses)
    if any(component[i] == component[-i] for i in range(1, n+1)):
        return None
    return tuple(int(component[i] > component[-i]) for i in range(1, n+1))


def implication_components(n, clauses):
    """Component numbers in topological order for a unit/binary implication graph."""
    graph = {j: [] for i in range(1, n+1) for j in (i, -i)}
    reverse = {i: [] for i in graph}
    for row in clauses:
        if len(row) not in (1, 2):
            raise ValueError('expected a unit or binary clause')
        a, b = row[0], row[-1]
        for u, v in ((-a, b), (-b, a)):
            graph[u].append(v)
            reverse[v].append(u)
    ordered, seen = [], set()
    for root in graph:
        if root in seen:
            continue
        seen.add(root)
        stack = [(root, iter(graph[root]))]
        while stack:
            site, following = stack[-1]
            neighbor = next(following, None)
            if neighbor is None:
                ordered.append(site)
                stack.pop()
            elif neighbor not in seen:
                seen.add(neighbor)
                stack.append((neighbor, iter(graph[neighbor])))
    component = {}
    for root in reversed(ordered):
        if root in component:
            continue
        index = len(component)
        stack = [root]
        component[root] = index
        while stack:
            site = stack.pop()
            for neighbor in reverse[site]:
                if neighbor not in component:
                    component[neighbor] = index
                    stack.append(neighbor)
    return component


def local_certificate():
    atoms = tuple(product(BITS, repeat=4))
    maxima, checked = [], 0
    for positive in combinations(range(4), 2):
        best = F()
        for present in atoms:
            if all(present):
                continue
            for enabled in atoms:
                field = [F(2)**(t*(1 if j in positive else -1)) for j, t in enumerate(enabled)]
                weights = [prod(r**b for r, b in zip(field, x))*F(1, 2)**sum(
                    keep*x[j]*(1-x[(j+1)%4]) for j, keep in enumerate(present)) for x in atoms]
                mass = F(weights[0]+weights[-1], sum(weights))
                assert mass <= F(5, 22)
                if present == (1, 1, 1, 0):
                    left, right = 1, field[0]
                    for r in field[1:]:
                        left, right = left+right/2, r*(left+right)
                    assert mass == (1+prod(field))/(left+right)
                    best = max(best, mass)
                checked += 1
        maxima.append(best)
    assert maxima == [F(5,22), F(5,22), F(5,23), F(5,23), F(20,97), F(1,5)]
    assert F(4,11)**8*F(17,3)**3 == F(321978368,5787689787) < F(7,10)**8
    return checked


def forest_controls():
    rows = [(1, -2, 3), (1, -2, -3), (2, 4, 5), (-3, 4, 6), (1, 5, -6)]
    patterns, checked = set(), 0
    for order in permutations(range(len(rows))):
        patterns.add(tuple(sorted(greedy_forest(rows, order))))
    for kept in sorted(patterns):
        selected = [rows[i] for i in kept]
        law = ForestLaw(7, selected)
        words = tuple(product(BITS, repeat=7))
        assert law.count == sum(not loss(x, selected) for x in words)
        for x in words:
            assert law.draw_probability(x) == F(int(not loss(x, selected)), law.count)
            checked += 1
    return len(patterns), checked


def exact_random_order_control(k):
    printed, short, ids, _ = cycle_image(k)
    n = max(abs(v) for row in short for v in row)
    edge = [tuple(map(abs, row)) for row in short]
    distribution = {0: F(1)}
    for _ in range(n-1):
        after = defaultdict(F)
        for mask, probability in distribution.items():
            groups = Union(range(1, n+1))
            for j, (i, v) in enumerate(edge):
                if mask >> j & 1:
                    groups.merge(i, v)
            choices = [j for j, (i, v) in enumerate(edge) if groups.root(i) != groups.root(v)]
            share = probability/len(choices)
            for j in choices:
                after[mask | (1 << j)] += share
        distribution = after
    assert sum(distribution.values()) == 1
    failures = Counter(sum(1 << j for j, row in enumerate(short) if loss(x, [row]))
                       for x in product(BITS, repeat=n))
    certificates = [(bad, count) for bad, count in failures.items() if 8*bad.bit_count() < 3*k]
    perfect, passing = defaultdict(F), defaultdict(F)
    for tree, price in distribution.items():
        z = sum(count << (n-1-(tree & bad).bit_count()) for bad, count in failures.items())
        passed = sum(count << (n-1-(tree & bad).bit_count()) for bad, count in certificates)
        perfect[z] += price*(failures[0] << (n-1))
        passing[z] += price*passed
        # All unselected private pads are free in the full center word.
        if k == 2:
            signed_rows = [row for i, row in enumerate(printed) if i%2 == 0 and tree >> ids[i] & 1]
            assert ForestLaw(n+len(short), signed_rows).count == z*(1 << (len(short)-tree.bit_count()))
    exact = sum(v/z for z, v in perfect.items())
    ceiling = sum(v/z for z, v in passing.items())
    assert 0 < exact <= ceiling < F(7, 10)**k
    return len(distribution), exact, ceiling


def printed_controls():
    rng = Random(723904)
    draws = witnesses = 0
    last = None
    for k in (3, 5, 16, 64):
        for decorated in (False, True):
            printed, short, ids, fibers = cycle_image(k, decorated)
            counts = Counter(abs(v) for row in printed for v in row)
            assert len(printed) == 12*(k+decorated) and max(counts.values()) == 6+2*decorated
            assert len(set(printed)) == len(printed) and all(len(set(map(abs, c))) == 3 for c in printed)
            gauge, gauged, _, _ = zero_gauge(printed)
            variants = [gauged]
            for _ in range(4):
                signs = [1 if rng.randrange(2) else -1 for _ in range(max(counts))]
                new = [tuple(v*signs[abs(v)-1] for v in row) for row in printed]
                rng.shuffle(new)
                variants.append([tuple(rng.sample(c, len(c))) for c in new])
            for variant in variants:
                witness = complementary_witness(variant)
                assert witness is not None and loss(witness, variant) == 0
                witnesses += 1
            for _ in range(12):
                kept, word = forest_proposal(gauged, rng)
                original = tuple(bit ^ gauge[j] for j, bit in enumerate(word, 1))
                assert len({ids[i] for i in kept}) == len(kept) == 4*k-1+4*decorated
                assert loss(word, [gauged[i] for i in kept]) == 0
                native = loss(word, gauged)
                assert native == loss(original, printed) == loss(original, short)
                regular = range(2 if decorated else 1, k+1)
                mixed = sum(len({original[i-1] for i in fibers[j]}) > 1 for j in regular)
                assert mixed <= native
                draws += 1
                if k == 64 and not decorated:
                    last = len(kept), native
    return draws, witnesses, last


if __name__ == '__main__':
    print(f'Verified {local_certificate()} conditional four-clone tables and all six oriented maxima.')
    patterns, atoms = forest_controls()
    print(f'All {atoms} tree-message atom probabilities agree with enumeration on {patterns} greedy forests.')
    for k in (2, 3):
        trees, exact, ceiling = exact_random_order_control(k)
        print(f'Across all {trees} priority trees at k={k}, perfect probability {float(exact):.10f}, '
              f'probability below the largest verifier ceiling {float(ceiling):.10f}.')
    draws, witnesses, example = printed_controls()
    print(f'Checked {draws} full forest draws and {witnesses} printed SCC witnesses.')
    print(f'The final gauged k=64 control retained {example[0]} rows and failed {example[1]} native rows.')
