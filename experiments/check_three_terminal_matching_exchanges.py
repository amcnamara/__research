"""Exhaust perfect covers, raw auxiliaries, support exchanges and stopped proposal prices."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, permutations, product
from math import comb
from random import Random
from types import SimpleNamespace

from alternating_cycles_on_diamond_matching_guides import MatchingSource, alternating_components, recombinant
from balanced_native_witnesses_from_seven_windows import balanced_source, recurrence
from check_alternating_cycles_on_diamond_matching_guides import enumerate_covers
from check_xor_output_parity_path import small
from common_physical_table_on_a_universal_clause_graph import enabled_raw_corners
from completing_balanced_physical_witnesses import GrowingParityStage
from native_witness_weights_on_the_common_template import registered_error
from physical_bias_on_sparse_matching_chains import prepare_physical_draw
from retained_witnesses_for_exact_balanced_completion import GuideOrientationLaw
from three_terminal_matching_exchanges import TerminalGuide, TerminalPaths, odd, three_banks


def edge_mask(perm):
    return sum(1 << (len(perm)*i+j) for i, j in enumerate(perm))


def support_closure(initial, permutations_, arity):
    available = set(initial)
    masks = {p: edge_mask(p) for p in permutations_}
    rounds = []
    while True:
        old = available.copy()
        for pool in combinations(old, min(arity, len(old))):
            mask = 0
            for parent in pool:
                mask |= masks[parent]
            available.update(p for p in permutations_ if masks[p] & ~mask == 0)
        if old == available:
            return available, rounds
        rounds.append(available-old)


def coarse_controls():
    test3 = test4 = 0
    perms = tuple(permutations(range(3)))
    for n in range(1, 7):
        for pool in combinations(perms, n):
            assert support_closure(pool, perms, 2)[0] == set(pool)
            all_edges = set().union(*(set(enumerate(p)) for p in pool))
            full = {p for p in perms if set(enumerate(p)) <= all_edges}
            assert support_closure(pool, perms, 3)[0] == full
            test3 += 1
    perms = tuple(permutations(range(4)))
    rng = Random(29063)
    fixed_one = [p for p in perms if sum(i == j for i, j in enumerate(p)) == 1]
    identity = tuple(range(4))
    special = tuple(next(p for p in fixed_one if p[i] == i) for i in range(4))
    _, layers = support_closure(special, perms, 3)
    assert identity not in layers[0] and identity in layers[1]
    for n in range(1, 11):
        for _ in range(8):
            pool = rng.sample(perms, n)
            all_edges = set().union(*(set(enumerate(p)) for p in pool))
            full = {p for p in perms if set(enumerate(p)) <= all_edges}
            assert support_closure(pool, perms, 3)[0] == full
            test4 += 1
    return test3, test4, tuple(map(len, layers))


def local_auxiliaries(source):
    groups = [[] for _ in range(2*source.size)]
    for i, (a, b) in enumerate(source.arcs, 1):
        groups[a].append(i)
        groups[source.size+b].append(i)
    cursor, row, checked = len(source.arcs), 0, 0
    for group in groups:
        n = len(group)
        auxiliaries = list(range(cursor+1, cursor+(4 if n == 4 else 3)+1))
        cursor = auxiliaries[-1]
        count = 7+comb(n, 2)+(4 if n == 4 else 1)
        clauses = source.clauses[row:row+count]
        row += count
        for selection in product((0, 1), repeat=n):
            valid = []
            for private in product((0, 1), repeat=len(auxiliaries)):
                bits = dict(zip(group+auxiliaries, selection+private))
                if all(any(bits[abs(v)] != (v < 0) for v in clause) for clause in clauses):
                    valid.append(private)
                checked += count
            expected = (0, 0, 0) + ((int(any(selection[:2])),) if n == 4 else ())
            assert valid == ([expected] if sum(selection) == 1 else [])
    assert row == len(source.clauses) and cursor == source.names
    return checked


def fine_controls():
    totals = Counter()
    for k, length in ((1, 2), (2, 2), (3, 3)):
        source = three_banks(k, length)
        dp = TerminalPaths(source)
        b = (1 << k)+1
        assert source.size == 9*k+6*length
        assert len(source.arcs) == 21*k+12*length+6
        assert source.names == 75*k+48*length+12
        assert len(source.flags) == 6
        totals['local literal tests'] += local_auxiliaries(source)
        covers = enumerate_covers(source)
        assert dp.count == len(covers) == b**3+3*b+2
        assert {dp.unrank(i) for i in range(dp.count)} == covers
        coarse = {p: dp.coarse(p) for p in covers}
        assert Counter(coarse.values()) == {pi: b**sum(i == j for i, j in enumerate(pi)) for pi in dp.types}
        parents = dp.parents()
        assert len(set(parents)) == 5 and all(not odd(coarse[p]) for p in parents)
        assert set().union(*(set(enumerate(p)) for p in parents)) == set(source.arcs)
        words = {p: source.word(p) for p in covers}
        assert all(source.is_witness(w) for w in words.values())
        totals['literal witness rows'] += len(covers)*len(source.clauses)
        for p in covers:
            fixed = sum(i == j for i, j in enumerate(coarse[p]))
            assert sum((words[p] >> (f-1)) & 1 for f, _, _ in source.flags) == 2*fixed
            if odd(coarse[p]):
                parent = dp.even_neighbor(p)
                assert (words[p]^words[parent]).bit_count() == 4*length+4
                pool = (parent, parents[-1], parents[-2])
                assert all(any(p[i] == d[i] for d in pool) for i in range(source.size))
                for seed in covers:
                    if coarse[seed] == coarse[p]:
                        cycles = alternating_components(seed, parent)
                        take = [c for c in cycles if all(p[i] == parent[i] for i in c)]
                        assert recombinant(seed, parent, take) == p
                        totals['same-type bank imports'] += 1
            else:
                assert dp.realize_even(p) == p
            assert dp.realize_with_three(p) == p
            totals['constructed covers'] += 1
        for a in covers:
            if not odd(coarse[a]):
                continue
            for other in covers:
                if coarse[a] == coarse[other]:
                    continue
                fixed = sum(i == j for i, j in enumerate(coarse[other]))
                lower = {3: 4*length+4, 0: 6*length, 1: 8*length+2}[fixed]
                assert (words[a]^words[other]).bit_count() >= lower
                totals['cross-type raw distances'] += 1
        if k <= 2:
            for a, c in combinations(covers, 2):
                cycles = alternating_components(a, c)
                for take in product((0, 1), repeat=len(cycles)):
                    child = recombinant(a, c, [s for s, x in zip(cycles, take) if x])
                    assert child in covers and coarse[child] in (coarse[a], coarse[c])
                    totals['two-parent children'] += 1
        guide = TerminalGuide(dp, k)
        assert all(not guide.score(w) for w in (0, 1 << source.names))
        assert sum(guide.score(w) for w in words.values()) == 1
        rng = Random(8261+k)
        for _ in range(6):
            assert guide.draw(rng) in words.values() and guide.uniform_by_thinning(rng) in words.values()
            totals['guide or thinned draws'] += 2
    return dict(totals)


def shuffled():
    rng = Random(51305)
    checks = 0
    for k in (1, 2, 3):
        source = three_banks(k, max(2, k))
        direct = enumerate_covers(source)
        for _ in range(8):
            order = list(range(source.size))
            rng.shuffle(order)
            arcs = [(order[i], order[j]) for i, j in source.arcs]
            rng.shuffle(arcs)
            dp = TerminalPaths(MatchingSource(source.size, arcs))
            raw = {tuple(order[p[v]] for v in sorted(range(source.size), key=order.__getitem__)) for p in direct}
            assert {dp.unrank(i) for i in range(dp.count)} == raw
            assert set().union(*(set(enumerate(p)) for p in dp.parents())) == set(arcs)
            for p in raw:
                neighbor = dp.even_neighbor(p)
                assert neighbor in raw and not odd(dp.coarse(neighbor))
                checks += 1
    return checks


def costs():
    balls = 0
    for k in range(2, 53):
        b, n = (1 << k)+1, 123*k+12
        m = b**3+3*b+2
        u = F(3*b, m)
        p = k*u*u
        per_even, per_odd = (1-p)/(m-3*b), p/(3*b)
        cost = u*u/p + (1-u)**2/(1-p)
        assert cost-1 == (u-p)**2/(p*(1-p)) < F(1, k)
        assert p+(1-p)*per_odd/per_even == p/u
        assert u/p == F(m, 3*k*b) and (u/3)/(p/3) == u/p
        ball = 0
        for radius in range(4*k+4):
            ball += comb(n, radius)
            assert 8*radius <= n and F(b*ball, 1 << n) < p/3
            balls += 1
        assert 7**21 > 2**56  # H_2(1/8) < 2/3
        assert F(b, 1 << (n//3)) < F(3*k, 4*b**4) <= p/3
    return balls


def physical_controls():
    class BranchRandom(Random):
        def __init__(self, seed, fair):
            super().__init__(seed)
            self.fair, self.first = fair, True

        def getrandbits(self, k):
            if self.first:
                self.first = False
                assert k == 4
                return int(not self.fair)
            return super().getrandbits(k)

    source = three_banks(1, 2)
    guide = TerminalGuide(TerminalPaths(source), 1)
    padded = source.names+2
    registers = padded+1+9*comb(padded, 3)
    m = 48*comb(registers+2, 3)
    _, eta = registered_error(m, 1)
    assert eta < F(1, 1024)
    body, rows = small(2, {})
    seen = []

    @lru_cache(maxsize=2)
    def stage(endpoint):
        return GrowingParityStage(body.stage, {(0, 1): endpoint}, copies=2)

    def fixed(word):
        seen.append(word[0])
        return stage(word[0])

    def label(raw, rng):
        return bytes((int(guide.score(raw) == guide.rare/guide.odd_count),))

    sampler = prepare_physical_draw(GuideOrientationLaw(SimpleNamespace(m=4, width=1, draw=label), guide),
                                    fixed, body)
    for i in range(16):
        bits, colors = sampler(BranchRandom(28051+i, i % 2 == 0))
        assert set(bits) == {abs(v) for row in rows for v in row}
        assert len(colors) == (body.stage.base.spacer+1)*len(rows) and set(colors) <= {0, 1, 2}
        assert seen[-1] == bits[4]^bits[9]
    assert set(seen) == {0, 1}
    return len(source.clauses), registers, m, len(seen)


def indexed_first_stage():
    source = three_banks(1, 2)
    dp = TerminalPaths(source)
    padded, enabled = enabled_raw_corners(source.names, source.clauses)
    groups = defaultdict(list)
    for row in enabled:
        groups[tuple(map(abs, row))].append(tuple((-i if v < 0 else i) for i, v in enumerate(row, 1)))
    ranks = {scope: rank for rank, scope in enumerate(combinations(range(1, padded+1), 3)) if scope in groups}
    raws = [source.word(dp.unrank(i)) for i in range(dp.count)]
    tested = 0
    for (a, b, c), signs in groups.items():
        rank = (comb(padded, 3)-comb(padded-a+1, 3)+comb(padded-a, 2)
                -comb(padded-b+1, 2)+c-b-1)
        assert ranks[a, b, c] == rank
        private = list(range(padded+2+9*rank, padded+11+9*rank))
        names = dict(zip([1, 2, 3, 6, *range(7, 16)], [a, b, c, padded+1, *private]))
        _, printed = balanced_source(3, signs)
        block = [tuple(names[abs(v)]*(-1 if v < 0 else 1) for v in row)
                 for row in printed[:36+7*len(signs)]]
        for i, raw in enumerate(raws):
            triple = tuple(raw >> (v-1) & 1 for v in (a, b, c))
            values = dict(zip([a, b, c, padded+1, *private], [*triple, i % 2, *recurrence(triple)]))
            assert all(any(values[abs(v)] != (v < 0) for v in row) for row in block)
            tested += len(block)
    return len(groups), len(enabled), tested


if __name__ == "__main__":
    print("three-site banks, four-site banks and successive new four-site layers", coarse_controls(), flush=True)
    print("literal and fine matching controls", fine_controls(), flush=True)
    print("renamed and reordered covers constructed", shuffled(), flush=True)
    print("exact fair-arrival balls and stopped prices", costs(), flush=True)
    print("indexed balanced scopes, enabled proper clauses and literal first-stage evaluations",
          indexed_first_stage(), flush=True)
    print("literal source clauses, first-stage registers, indexed outer size and complete small lifts",
          physical_controls(), flush=True)
