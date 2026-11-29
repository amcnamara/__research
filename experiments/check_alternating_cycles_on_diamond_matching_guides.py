"""Check named diamond witnesses, their exchange hull and the balanced compiler controls."""

from fractions import Fraction as F
from itertools import combinations, product
from math import comb
from random import Random

from alternating_cycles_on_diamond_matching_guides import (
    DiamondGuide, OneFeedbackArcCovers, alternating_components, diamond_chain, recombinant,
)
from balanced_native_witnesses_from_seven_windows import balanced_source, extend_word
from completing_balanced_physical_witnesses import guard_choices, literal_truth
from native_witness_weights_on_the_common_template import registered_error
from sat_bit_from_ordered_neutral_cycles import GuardedCut


def enumerate_covers(source):
    choices = [set() for _ in range(source.size)]
    for a, b in source.arcs:
        choices[a].add(b)
    found = set()
    def visit(free, used, cover):
        if not free:
            found.add(tuple(cover))
            return
        a = min(free, key=lambda i: len(choices[i]-used))
        for b in choices[a]-used:
            cover[a] = b
            visit(free-{a}, used | {b}, cover)
    visit(set(range(source.size)), set(), [-1]*source.size)
    return found


def source_checks():
    rng = Random(27508)
    total = exchanges = rows = renamings = 0
    for k in range(1, 8):
        source = diamond_chain(k, k)
        dp = OneFeedbackArcCovers(source.size, source.arcs)
        covers = [dp.unrank(i) for i in range(dp.count)]
        direct = enumerate_covers(source)
        assert len(direct) == len(covers) == 2**k+1 and set(covers) == direct
        identity = covers[0]
        star = source.word(identity)
        assert (source.names, len(source.arcs), len(source.clauses)) == (33*k, 9*k, 76*k)
        branch = {p: sum(int(p[i] == k+2+2*i) << i for i in range(k)) for p in covers[1:]}
        missing = {e for e in source.arcs if all(p[e[0]] != e[1] for p in covers[1:])}
        assert len(missing) == 2*k and all(a == b for a, b in missing)
        for p in covers:
            w = source.word(p)
            assert source.is_witness(w)
            rows += len(source.clauses)
            if p != identity:
                assert (star^w).bit_count() == 6*k
                assert len(alternating_components(p, identity)) == 1
        for a, b in combinations(covers[1:], 2):
            parts = alternating_components(a, b)
            assert all(len(c) == 3 for c in parts)
            children = {recombinant(a, b, [c for i, c in enumerate(parts) if mask >> i & 1])
                        for mask in range(1 << len(parts))}
            ma, mb = branch[a], branch[b]
            assert {branch[v] for v in children} == {x for x in range(1 << k) if not (x^ma) & ~(ma^mb)}
            exchanges += len(children)
        for _ in range(6):
            order = list(range(source.size))
            rng.shuffle(order)
            arcs = [(order[a], order[b]) for a, b in source.arcs]
            rng.shuffle(arcs)
            oracle = OneFeedbackArcCovers(source.size, arcs)
            renamed = {tuple(order[p[old]] for old in sorted(range(source.size), key=order.__getitem__))
                       for p in direct}
            assert {oracle.unrank(i) for i in range(oracle.count)} == renamed
            renamings += 1
        total += len(covers)
    return total, exchanges, rows, renamings


def prices():
    tests = balls = 0
    for k in range(1, 81):
        m = (1 << k)+1
        u, p = F(1, m), F(k, m*m)
        ordinary = (1-p)/(m-1)
        c = u*u/p + (m-1)*u*u/ordinary
        assert c-1 == (u-p)**2/(p*(1-p))
        assert c < 1 + F(1, k)
        assert (p+(1-p)*p/ordinary) == m*p
        assert p+(1-p)*(u-p)/(1-p) == u
        assert ordinary*(1-(u-p)/(1-p)) == u
        n = 33*k
        cumulative = 0
        for h in range(6*k):
            cumulative += comb(n, h)
            assert F(cumulative, 1 << n) < p
            balls += 1
        tests += 1
    assert 5**20 < 2**47
    return tests, balls


def scored_guides():
    rng = Random(44965)
    scores = draws = 0
    for k in (1, 2, 4, 7):
        source = diamond_chain(k, k+1)
        guide = DiamondGuide(k, source)
        total = sum(guide.score(source.word(guide.paths.unrank(i))) for i in range(guide.count))
        assert total == 1 and not guide.score(0)
        scores += guide.count+1
        for _ in range(24):
            assert source.is_witness(guide.draw(rng))
            assert source.is_witness(guide.uniform_by_thinning(rng))
            draws += 2
    return scores, draws


def balanced_windows():
    source = diamond_chain(1, 1)
    dp = OneFeedbackArcCovers(source.size, source.arcs)
    padded = source.names+2
    declared, stage = balanced_source(source.names, source.clauses)
    enabled = {tuple(sorted(row, key=abs)) for row in stage}
    rng = Random(1873)
    chosen = rng.sample(stage, 28)
    table = guard_choices()
    cut = GuardedCut([(1, 2, 3)], 1, 1)
    raw_rows = programs = fibers = 0
    for index in range(dp.count):
        raw = source.word(dp.unrank(index)) | (rng.getrandbits(2) << source.names)
        extended = extend_word(padded, raw, rng.getrandbits(1))
        for row in stage:
            assert any(literal_truth(extended, v) for v in row)
        raw_rows += len(stage)
        for row in chosen:
            names = tuple(sorted(map(abs, row)))
            for signs in product((-1, 1), repeat=3):
                candidate = tuple(a*b for a, b in zip(names, signs))
                s = int(candidate in enabled)
                a, b, c = [literal_truth(extended, lit) for lit in candidate]
                opts = [d for d in range(2) if table[a, 1-s, d] and table[b, c, 1-d]]
                assert opts
                d = rng.choice(opts)
                x, y = rng.randrange(2), rng.randrange(2)
                truths = [(a, 1-s, d), (b, c, 1-d),
                          *((1, x^i, y^j) for i, j in product((0, 1), repeat=2))]
                for truth in truths:
                    helpers = rng.choice(table[truth])
                    assert cut.score((0, 1, 0, *truth, *helpers)) == 9
                programs += 6
                fibers += sum(len(table[truth]) for truth in truths)
    program_rows = 48*comb(declared+2, 3)
    _, eta = registered_error(program_rows, 1)
    assert eta < F(1, 1024)
    return declared, len(stage), program_rows, raw_rows, programs, fibers


if __name__ == "__main__":
    print("named covers, alternating children, literal CNF rows and shuffled layouts", source_checks(), flush=True)
    print("exact proposal prices and hard edit balls", prices(), flush=True)
    print("normalized guide scores and guide/thinned draws", scored_guides(), flush=True)
    print("actual balanced registers, first-stage rows, indexed outer size, checked rows, outer slots and fillings",
          balanced_windows(), flush=True)
