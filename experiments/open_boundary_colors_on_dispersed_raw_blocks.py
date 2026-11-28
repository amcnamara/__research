"""Compare dispersed-block color conditioning with native transfer at fixed words."""

from fractions import Fraction
from itertools import combinations, product
from math import prod
from random import Random

from interior_selector_marginal import W, mul, trace_chain
from packet_conditionals_at_fixed_raw_words import BITS, CLOSED, OPEN, add, gate, inside


class Dispersed:
    """Two free pairs of sites linked in the source through one clamped raw bit."""

    def __init__(self, tau, pinned):
        self.owners = []
        self.tables = []
        # Lit indices are one based. The clamped fifth site belongs to both old scopes.
        clauses = ((1, -2, 5), (3, 4, -5), (-1, 2, 5), (-3, 4, 5))
        order = (0, 2, 1, 3, 4)
        for i in order:
            owner = None if i == 4 else i // 2
            self.append(owner, lambda pair, i=i: inside((
                int(tau[i] or not (pinned if i == 4 else pair[i % 2])),)))
        for j, clause in enumerate(clauses):
            owner = (abs(clause[0]) - 1) // 2

            def work(pair, clause=clause, j=j):
                vals = []
                for lit in clause:
                    i = abs(lit) - 1
                    bit = pinned if i == 4 else pair[i % 2]
                    vals.append(bit ^ (lit < 0))
                return gate(tau[5+j], *vals)

            self.append(owner, work)
        for t in tau:
            self.append(None, lambda _, t=t: add(inside((int(t or not g),)) for g in BITS))
        for i in range(len(tau)):
            a, b = tau[i-1], tau[i]
            self.append(None, lambda _, a=a, b=b: inside((int(not a or b), int(not b or a))))
        self.append(None, lambda _: inside((tau[0],), True))
        self.h = len(self.tables)
        self.weights = ((1, 3, 0, 7), (5, 2, 1, 4))

    def append(self, owner, local):
        self.owners.append(owner)
        values = tuple(product(BITS, repeat=2)) if owner is not None else [None]
        self.tables.append([local(pair) for pair in values])

    def direct(self, opens):
        result = 0
        for words in product(range(4), repeat=2):
            terms = []
            for j, (owner, options) in enumerate(zip(self.owners, self.tables)):
                table = options[words[owner] if owner is not None else 0]
                boundary = OPEN[int(j == self.h-1)] if j in opens else CLOSED
                terms.append(mul(table, boundary))
            result += prod(w[x] for w, x in zip(self.weights, words)) * trace_chain(terms)
        return result

    def color_sum(self, opens):
        """Sum independent pin-conditioned raw-block tables for each ternary color word."""
        colors = range(3)
        prefix_weights = {}
        for word in product(colors, repeat=len(opens)):
            exposed = dict(zip(opens, word))
            factors = [list(w) for w in self.weights]
            constant = 1
            for j, (owner, options) in enumerate(zip(self.owners, self.tables)):
                prev = (j-1) % self.h
                rows = [(exposed[prev] - int(prev == self.h-1)) % 3] if prev in exposed else colors
                cols = [exposed[j]] if j in exposed else colors
                sums = [sum(tab[a][b] for a in rows for b in cols) for tab in options]
                if owner is None:
                    constant *= sums[0]
                else:
                    factors[owner] = [w*s for w, s in zip(factors[owner], sums)]
            prefix_weights[word] = constant * prod(map(sum, factors))
        scale = 3**len(opens) * (W-1)**(self.h-len(opens))
        return scale * sum(prefix_weights.values()), prefix_weights


def exception_search():
    """Compare short connected witnesses with exhaustive pin deletion at a toy cap."""
    scopes = [{0, 1, 2}, {2, 3, 5}, {0, 3}, {4, 5, 6}, {5, 6}, {6}]
    sites = set(range(7))
    cap = 5

    def witness(free):
        seen = set()
        for root in sorted(free):
            if root in seen:
                continue
            queue = [root]
            chosen = set()
            touched = set()
            while queue:
                site = queue.pop()
                if site in seen:
                    continue
                chosen.add(site)
                seen.add(site)
                for j, scope in enumerate(scopes):
                    if site in scope:
                        touched.add(j)
                        queue.extend(sorted((scope & free) - seen))
                if len(chosen) + len(touched) > cap:
                    assert len(chosen) <= cap + 1
                    return chosen
        return set()

    def find(free, depth):
        obstruction = witness(free)
        if not obstruction:
            return True
        return depth > 0 and any(find(free - {v}, depth - 1) for v in obstruction)

    count = 0
    for mask in product(BITS, repeat=len(sites)):
        free = {v for v, bit in enumerate(mask) if bit}
        for depth in range(3):
            possible = any(not witness(free - set(extra)) for j in range(depth+1)
                           for extra in combinations(free, j))
            assert find(free, depth) == possible
            count += 1
    return count


def original_work_bounds():
    d, r = 512, Fraction(1, 1 << 28)
    growth = 4*d
    gamma = Fraction(1, 1 << 14)
    s = growth * r
    propagated = (d+1) * r / gamma / (1-s/gamma)**2
    recursive = Fraction(d+1, 1 << 13) / (1-Fraction(growth, 1 << 13))**2
    assert propagated < Fraction(1, 20) and recursive < Fraction(1, 8)
    assert 3*growth < 1 << 13 and 3*d*d*r < 1
    beta = (d+1)*r*(1+d*d*r)/(1-d*d*r)**3
    assert beta < Fraction(1, 1000)


def main():
    rng = Random(1342)
    comparisons = color_words = 0
    for pinned, all_tau in product(BITS, (0, 1, None)):
        tau = tuple(rng.randrange(2) if all_tau is None else all_tau for _ in range(9))
        ring = Dispersed(tau, pinned)
        last = ring.h-1
        for opens in ((), (0,), (last,), (last, 0), (0, 1, 2), (1, 4, 7, last),
                      tuple(sorted(rng.sample(range(ring.h), 4)))):
            actual, colors = ring.color_sum(opens)
            assert all(value > 0 for value in colors.values())
            assert actual == ring.direct(opens)
            color_words += len(colors)
            comparisons += 1
        # Conditioning on an opened boundary's color gives a partition of its weight.
        assert len(ring.color_sum((last, 0))[1]) == 9
    original_work_bounds()
    masks = exception_search()
    print(f"{comparisons} native fixed-selector transfers agreed for {color_words} open-boundary "
          f"color words across two weighted raw blocks; {masks} exception searches and degree-512 bounds passed.")


if __name__ == "__main__":
    main()
