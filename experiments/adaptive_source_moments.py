"""Exact feedback and reset controls for truncated affine moment measurements."""

from fractions import Fraction as Q
from functools import lru_cache
from itertools import permutations, product
from math import gcd


class Readout:
    def __init__(self, generators, signs, degree):
        labels = {0}
        for _ in range(degree):
            labels.update({x ^ g for x in labels for g in generators})
        self.labels = sorted(labels)
        indices = {x: i for i, x in enumerate(self.labels)}
        self.next = [[indices.get(x ^ g, i) for i, x in enumerate(self.labels)] for g in generators]
        self.signs = signs
        self.vacuum = (1,) + (0,)*(len(labels)-1)
        self.sites = tuple(range(len(generators)))

    def branches(self, state, site):
        move = self.next[site]
        norm = sum(x*x for x in state)
        for sign in (-1, 1):
            updated = list(state)
            for i, x in enumerate(state):
                j = move[i]
                physical_sign = self.signs[site] if i != j else 1
                updated[j] += sign*physical_sign*x
            length = sum(x*x for x in updated)
            if length:
                factor = gcd(*updated)
                if next(x for x in updated if x) < 0:
                    factor = -factor
                yield sign, Q(length, 4*norm), tuple(x//factor for x in updated)

    def adaptive_costs(self, bonus, resets):
        @lru_cache(None)
        def classical(label, sites, left):
            if not sites:
                return Q(1)
            choices = [classical(0, sites, left-1)] if left else []
            for site in sites:
                rest = tuple(j for j in sites if j != site)
                moved = self.next[site][label]
                price = bonus if moved != label else 1
                choices.append(price*(classical(label, rest, left)+classical(moved, rest, left))/2)
            return max(choices)

        @lru_cache(None)
        def quantum(state, sites, left):
            if not sites:
                return Q(1)
            choices = [quantum(self.vacuum, sites, left-1)] if left else []
            for site in sites:
                rest = tuple(j for j in sites if j != site)
                choices.append(sum(prob*(bonus if sign == -1 else 1)*quantum(child, rest, left)
                                   for sign,prob,child in self.branches(state, site)))
            return max(choices)

        walk, word = classical(0, self.sites, resets), quantum(self.vacuum, self.sites, resets)
        assert word <= walk
        return word, walk

    def best_success(self, allowed, resets, order=None):
        @lru_cache(None)
        def choose(state, sites, left, minus):
            if not sites:
                return Q(allowed(minus))
            choices = [choose(self.vacuum, sites, left-1, minus)] if left else []
            for site in (sites[:1] if order is not None else sites):
                rest = tuple(j for j in sites if j != site)
                choices.append(sum(prob*choose(child, rest, left, minus | (int(sign < 0) << site))
                                   for sign,prob,child in self.branches(state, site)))
            return max(choices)
        return choose(self.vacuum, self.sites if order is None else order, resets, 0)


def disjoint_checks():
    model = Readout((1,2,3,4,8,12), (1,1,-1,1,1,-1), 1)
    def valid(mask):
        return all(((mask >> bit) & 7).bit_count()%2 for bit in (0,3))
    best = model.best_success(valid, 0)
    fixed = max(model.best_success(valid, 0, order) for order in permutations(model.sites))
    assert fixed <= best and best < 1
    assert model.best_success(valid, 1) == 1
    for resets in (0,1):
        model.adaptive_costs(Q(21,20), resets)
    return fixed,best


def graph_checks():
    # A two-edge path: three physical vertices then their two physical edge outputs.
    gens = (1,2,4,3,6)
    model = Readout(gens, (1,1,1,-1,-1), 1)
    def valid(mask):
        return all(sum((mask >> i) & 1 for i in triple)%2 for triple in ((0,1,3),(1,2,4)))
    word_mgf, walk_mgf = model.adaptive_costs(Q(21,20), 0)
    success = model.best_success(valid, 0)
    assert 0 < success < 1 and word_mgf <= walk_mgf
    # A fresh native read of two endpoints and their edge, used for replay.
    for triple in ((0,1,3),(1,2,4)):
        frontier = [((), Q(1), model.vacuum)]
        for site in triple:
            frontier = [(prefix+(sign,), mass*p, new)
                        for prefix,mass,state in frontier for sign,p,new in model.branches(state,site)]
        assert len(frontier) == 4 and all(mass == Q(1,4) and a*b*c == -1
                                         for (a,b,c),mass,_ in frontier)
    return success


def separator_check():
    ps = (Q(1,2**40), Q(1,7), 1-Q(1,2**40)-Q(1,7))
    expected = sum(p*(1/p) for p in ps)
    assert expected == 3
    return expected


if __name__ == '__main__':
    print('Two-block optimum, fixed and adaptive:',disjoint_checks())
    print('Adaptive perfect-word probability on shared two-edge path:',graph_checks())
    print('Expected separator replays with rare positive evidence:',separator_check())
