"""Perfect matching witnesses, alternating-cycle exchange and a public path-count sampler."""

from collections import deque
from fractions import Fraction
from itertools import combinations, product

from completing_balanced_physical_witnesses import BalancedMaxima, balanced_full_sampler, balanced_orientation_sampler
from retained_witnesses_for_exact_balanced_completion import GuideOrientationLaw


def named_exact_one_groups(edge_count, groups):
    """Print proper ternary clauses with a unique extension of each exactly-one choice."""
    names = edge_count
    clauses = []
    flags = []
    for group in groups:
        if not 1 <= len(group) <= 4:
            raise ValueError("expected between one and four choices on each side")
        zero = tuple(range(names+1, names+4))
        names += 3
        for bits in product((0, 1), repeat=3):
            if any(bits):
                clauses.append(tuple(-v if bit else v for v, bit in zip(zero, bits)))
        for a, b in combinations(group, 2):
            clauses.append((-a, -b, zero[0]))
        if len(group) <= 3:
            clauses.append(tuple(group)+zero[:3-len(group)])
        else:
            a, b, c, d = group
            names += 1
            flag = names
            flags.append((flag, a, b))
            clauses.extend(((-a, flag, zero[0]), (-b, flag, zero[0]),
                                 (a, b, -flag), (flag, c, d)))
    return names, clauses, flags


class MatchingSource:
    """Edge indicators with a unique proper-ternary extension for every perfect matching."""

    def __init__(self, size, arcs):
        self.size = size
        self.arcs = tuple(arcs)
        self.edge = {arc: i for i, arc in enumerate(self.arcs)}
        if len(self.edge) != len(self.arcs):
            raise ValueError("parallel named arcs require separate endpoints")
        groups = [[] for _ in range(2*size)]
        for i, (u, v) in enumerate(self.arcs, 1):
            if not 0 <= u < size or not 0 <= v < size:
                raise ValueError("an arc endpoint is outside the declared graph")
            groups[u].append(i)
            groups[size+v].append(i)
        self.names, self.clauses, self.flags = named_exact_one_groups(len(self.arcs), groups)

    def word(self, cover):
        if len(cover) != self.size or len(set(cover)) != self.size:
            raise ValueError("a perfect matching uses each right vertex once")
        try:
            value = sum(1 << self.edge[v, w] for v, w in enumerate(cover))
        except KeyError as exc:
            raise ValueError("the matching uses an absent edge") from exc
        for flag, a, b in self.flags:
            if value & ((1 << (a-1)) | (1 << (b-1))):
                value |= 1 << (flag-1)
        return value

    def is_witness(self, word):
        return 0 <= word < 1 << self.names and all(
            any(((word >> (abs(v)-1)) & 1) != (v < 0) for v in row) for row in self.clauses)

    def full_sampler(self, retained, draw_cover):
        return balanced_full_sampler(self.names, self.clauses, retained, lambda rng: self.word(draw_cover(rng)))

    def guide_proposal(self, retained, guide):
        maximum = BalancedMaxima(self.names, self.clauses)
        return balanced_orientation_sampler(maximum, retained, GuideOrientationLaw(maximum, guide))


def diamond_chain(k, return_length):
    if k < 1 or return_length < 1:
        raise ValueError("expected at least one diamond and one return arc")
    n = 3*k+return_length
    middle = [(k+1+2*i, k+2+2*i) for i in range(k)]
    back = [k, *range(3*k+1, n), 0]
    arcs = [(i, i) for i in range(n)]
    for i, pair in enumerate(middle):
        for v in pair:
            arcs.extend(((i, v), (v, i+1)))
    arcs.extend(zip(back, back[1:]))
    return MatchingSource(n, arcs)


def alternating_components(first, second):
    """Return the nontrivial orbits of first^{-1} second on left vertices."""
    if len(first) != len(second) or set(first) != set(range(len(first))) or set(second) != set(first):
        raise ValueError("expected two permutations of the same right vertices")
    inverse = {v: i for i, v in enumerate(first)}
    used = set()
    result = []
    for start in range(len(first)):
        if start in used or first[start] == second[start]:
            continue
        cycle = []
        i = start
        while i not in used:
            cycle.append(i)
            used.add(i)
            i = inverse[second[i]]
        result.append(tuple(cycle))
    return tuple(result)


def recombinant(first, second, cycles):
    word = list(first)
    for cycle in cycles:
        for i in cycle:
            word[i] = second[i]
    return tuple(word)


class OneFeedbackArcCovers:
    """Count and unrank cycle covers from arbitrarily ordered arcs with all loops present."""

    def __init__(self, size, arcs):
        arcs = tuple(arcs)
        if size < 1 or any(not 0 <= u < size or not 0 <= v < size for u, v in arcs):
            raise ValueError("expected arcs on the declared nonempty vertex set")
        self.identity = tuple(range(size))
        if not {(i, i) for i in range(size)} <= set(arcs) or len(arcs) != len(set(arcs)):
            raise ValueError("expected a simple directed graph having all self-loops")
        forward = [(u, v) for u, v in arcs if u != v]
        for omitted in [None, *forward]:
            after = [[] for _ in range(size)]
            indegree = [0]*size
            for u, v in forward:
                if (u, v) != omitted:
                    after[u].append(v)
                    indegree[v] += 1
            todo = deque(i for i in range(size) if indegree[i] == 0)
            order = []
            while todo:
                i = todo.popleft()
                order.append(i)
                for j in after[i]:
                    indegree[j] -= 1
                    if indegree[j] == 0:
                        todo.append(j)
            if len(order) == size:
                break
        else:
            raise ValueError("deleting one non-loop arc did not make the graph acyclic")
        self.feedback = omitted
        self.after = after
        self.paths = [0]*size
        self.count = 1
        if omitted is not None:
            tail, head = omitted
            self.paths[tail] = 1
            for i in reversed(order):
                if i != tail:
                    self.paths[i] = sum(self.paths[j] for j in after[i])
            self.count += self.paths[head]

    def unrank(self, index):
        if not 0 <= index < self.count:
            raise ValueError("cover index outside its exact range")
        if index == 0:
            return self.identity
        index -= 1
        tail, i = self.feedback
        word = list(self.identity)
        word[tail] = i
        while i != tail:
            for j in self.after[i]:
                if index < self.paths[j]:
                    word[i] = j
                    i = j
                    break
                index -= self.paths[j]
            else:
                raise AssertionError("path count ended before reaching the feedback tail")
        return tuple(word)

    def uniform(self, rng):
        return self.unrank(rng.randrange(self.count))


class DiamondGuide:
    """One positive rational mass on the identity, equal mass on every routed cover."""

    def __init__(self, k, source):
        self.source = source
        self.paths = OneFeedbackArcCovers(source.size, source.arcs)
        self.count = self.paths.count
        if self.count != (1 << k)+1:
            raise ValueError("the input did not have the prescribed diamond count")
        self.rare = Fraction(k, self.count**2)
        self.other = (1-self.rare)/(self.count-1)
        self.star = source.word(self.paths.identity)

    def score(self, word):
        if not self.source.is_witness(word):
            return Fraction(0)
        return self.rare if word == self.star else self.other

    def draw(self, rng):
        if rng.randrange(self.rare.denominator) < self.rare.numerator:
            return self.star
        return self.source.word(self.paths.unrank(rng.randrange(1, self.count)))

    def uniform_by_thinning(self, rng):
        acceptance = self.rare/self.other
        while True:
            word = self.draw(rng)
            if word == self.star or rng.randrange(acceptance.denominator) < acceptance.numerator:
                return word

    def physical_proposal(self, retained):
        return self.source.guide_proposal(retained, self)
