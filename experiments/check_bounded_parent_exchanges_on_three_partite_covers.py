"""Independent exact covers, finite population closures and source-to-physical controls."""

from collections import Counter
from fractions import Fraction as F
from functools import lru_cache, reduce
from itertools import combinations
from math import comb
from operator import or_
from random import Random
from types import SimpleNamespace

from balanced_native_witnesses_from_seven_windows import balanced_source, recurrence
from bounded_parent_exchanges_on_three_partite_covers import (
    RowColumnCovers, SuppressedColumnGuide, supported, transversal_pairs,
)
from check_xor_output_parity_path import small
from check_importance_of_unverified_hidden_witnesses import BranchRandom
from completing_balanced_physical_witnesses import GrowingParityStage
from native_witness_weights_on_the_common_template import registered_error
from physical_bias_on_sparse_matching_chains import prepare_physical_draw
from retained_witnesses_for_exact_balanced_completion import GuideOrientationLaw


def independent_covers(src):
    """Algorithm X consuming only triples and the three declared parts."""
    n = src.part_size
    columns = {i: set() for i in range(3*n)}
    edges = [tuple(v+j*n for j, v in enumerate(t)) for t in src.triples]
    for i, triple in enumerate(edges):
        for v in triple:
            columns[v].add(i)
    answer = set()
    nodes = 0

    def search(mask):
        nonlocal nodes
        nodes += 1
        if not columns:
            answer.add(mask)
            return
        site = min(columns, key=lambda v: len(columns[v]))
        for i in tuple(columns[site]):
            removed = []
            for v in edges[i]:
                rows = columns.pop(v)
                removed.append((v, rows))
                for old in rows:
                    for w in edges[old]:
                        if w != v:
                            columns[w].remove(old)
            search(mask | (1 << i))
            for v, rows in reversed(removed):
                columns[v] = rows
                for old in rows:
                    for w in edges[old]:
                        if w != v:
                            columns[w].add(old)

    search(0)
    return answer, nodes


def logical():
    matrices = 0
    for r in (3, 4):
        masks = [sum(1 << (r*i+j) for i, j in enumerate(p)) for p in transversal_pairs(r)]
        found = {x for x in range(1 << (r*r)) if all((x&m).bit_count() == 1 for m in masks)}
        rows = {sum(1 << (r*i+j) for j in range(r)) for i in range(r)}
        cols = {sum(1 << (r*i+j) for i in range(r)) for j in range(r)}
        assert found == rows | cols
        matrices += 1 << (r*r)
    return matrices


def closure(bank, words, arity):
    known = set(bank)
    rounds = []
    while known != words:
        old = known.copy()
        unseen = words-known
        for pool in combinations(old, min(len(old), arity)):
            union = reduce(or_, pool, 0)
            known.update(x for x in unseen if x & ~union == 0)
        if known == old:
            break
        rounds.append(len(known)-len(old))
    return known, rounds


def check_cnf(src, raw):
    bits = raw.to_bytes((src.names+7)//8, 'little')
    for row in src.clauses:
        if not any((bits[(abs(v)-1)//8] >> ((abs(v)-1) % 8) & 1) != (v < 0) for v in row):
            return False
    return True


def graph_shape(family):
    r, s = family.r, family.marks
    t, src = len(family.checks), family.source
    assert src.part_size == (5*r-4)*t+r*(2+3*s)
    assert len(src.triples) == len(set(src.triples)) == (11*r-10)*t+r*(4+7*s)
    assert src.names == (56*r-46)*t+r*(22+34*s)
    assert max(map(len, src.incident)) == 3
    assert all(len(set(map(abs, row))) == len(row) == 3 for row in src.clauses)
    seen = {0}
    todo = [0]
    while todo:
        v = todo.pop()
        for edge in src.incident[v]:
            for part, j in enumerate(src.triples[edge-1]):
                w = j+part*src.part_size
                if w not in seen:
                    seen.add(w)
                    todo.append(w)
    assert len(seen) == 3*src.part_size


def fine_covers():
    total = Counter()
    for r, marks in ((3, 1), (4, 1), (5, 1), (4, 2)):
        family = RowColumnCovers(r, marks, spread=False, copies=1)
        graph_shape(family)
        src = family.source
        observed = family.bank()
        assert reduce(or_, observed) == (1 << len(src.triples))-1
        words = {family.from_bank(i, observed) for i in range(family.count)}
        assert len(words) == family.count and all(src.is_witness(w) for w in words)
        if r <= 4 and marks == 1:
            complete, nodes = independent_covers(src)
            assert words == complete
            total['independent search nodes'] += nodes
            total['independently found matchings'] += len(complete)
        for w in words:
            assert check_cnf(src, w)
            total['proper literal rows'] += len(src.clauses)
        row_words = {family.unrank(i) for i in range(family.first_column)}
        for a in range(2, r):
            found, _ = closure(observed, words, a)
            assert found == row_words
            total['complete subthreshold closures'] += 1
        if marks == 1:
            assert closure(observed, words, r) == (words, [len(words)-len(observed)])
        else:
            assert not any(supported(family.unrank(family.count-1-1), pool)
                           for pool in combinations(observed, r))
        star = family.unrank(family.first_column)
        if marks == 1:
            for pool in combinations(words-{star}, r-1):
                assert not supported(star, pool)
                total['other-parent pools missing one column'] += 1
        guide = SuppressedColumnGuide(family)
        assert sum(guide.score(w) for w in words) == 1 and guide.score(0) == 0
        rng = Random(160+r+marks)
        for _ in range(4):
            assert guide.draw(rng) in words and guide.uniform_by_thinning(rng) in words
            total['guide or thinned draws'] += 2
        total['all constructed matchings'] += len(words)
    return dict(total)


def ordering_bounds():
    tests = 0
    for r in range(3, 32):
        nr = 1 << (r-1).bit_length()
        coverage = Counter()
        for mask in range(nr):
            z = [i for i in range(r) if not (mask&i).bit_count() % 2]
            o = [i for i in range(r) if (mask&i).bit_count() % 2]
            for order in (z+o, z[::-1]+o[::-1]):
                at = {v: i for i, v in enumerate(order)}
                for a, b in combinations(range(r), 2):
                    coverage[a, b] += abs(at[a]-at[b])
        assert min(coverage.values())*4 >= r*(2*nr)
        tests += len(coverage)
    family = RowColumnCovers(4, 1)
    graph_shape(family)
    src = family.source
    words = [family.unrank(i) for i in range(family.count)]
    pairs = 0
    minimum = src.names
    for i in range(family.first_column, family.count):
        for j in range(family.count):
            if family.address(i)[:2] == family.address(j)[:2]:
                continue
            distance = (words[i]^words[j]).bit_count()
            assert 2*distance >= len(family.checks)*(family.r-1) and 336*distance >= src.names
            minimum = min(minimum, distance)
            pairs += 1
    assert all(check_cnf(src, words[i]) for i in (0, family.first_column, family.count-1))
    return tests, pairs, src.names, minimum, 3*len(src.clauses)


def indexed_and_physical():
    family = RowColumnCovers(3, 1, spread=False)
    src = family.source
    rng = Random(5911)
    rows = rng.sample(src.clauses, 24)
    padded = src.names+2
    registers = padded+1+9*comb(padded, 3)
    program = 48*comb(registers+2, 3)
    _, eta = registered_error(program, 1)
    assert eta < F(1, 1 << 30)
    evaluations = 0
    for row in rows:
        a, b, c = sorted(map(abs, row))
        rank = (comb(padded, 3)-comb(padded-a+1, 3)+comb(padded-a, 2)
                -comb(padded-b+1, 2)+c-b-1)
        own = list(range(padded+2+9*rank, padded+11+9*rank))
        ordered = sorted(row, key=abs)
        normalized = [(-j if v < 0 else j) for j, v in enumerate(ordered, 1)]
        _, block = balanced_source(3, [normalized])
        rename = dict(zip([1, 2, 3, 6, *range(7, 16)], [a, b, c, padded+1, *own]))
        for i in range(family.count):
            word = family.unrank(i)
            bits = tuple((word >> (v-1)) & 1 for v in (a, b, c))
            vals = dict(zip([a, b, c, padded+1, *own], [*bits, i % 2, *recurrence(bits)]))
            assert all(any(vals[rename[abs(v)]] != (v < 0) for v in s) for s in block[:43])
            evaluations += 43
    guide = SuppressedColumnGuide(family)
    body, native_rows = small(2, {})
    seen = []

    @lru_cache(maxsize=2)
    def stage(endpoint):
        return GrowingParityStage(body.stage, {(0, 1): endpoint}, copies=2)

    def fixed(label):
        seen.append(label[0])
        return stage(label[0])

    label = SimpleNamespace(m=4, width=1, draw=lambda raw, rng: bytes((int(raw == guide.star),)))
    draw = prepare_physical_draw(GuideOrientationLaw(label, guide), fixed, body)
    for i in range(16):
        bits, colors = draw(BranchRandom(4702+i, i % 2 == 0, 4))
        assert set(bits) == {abs(v) for row in native_rows for v in row}
        assert len(colors) == (body.stage.base.spacer+1)*len(native_rows) and set(colors) <= {0, 1, 2}
        assert seen[-1] == bits[4]^bits[9]
    assert set(seen) == {0, 1}
    return evaluations, registers, program, len(seen)


def prices():
    cases = 0
    for r in range(3, 25):
        for s in range(1, 25):
            b = 1 << s
            m = b**r+r*b+r-1
            p, e = F(1, m), F(r*s, m*m)
            assert 0 < e < p and 1+(p-e)**2/(e*(1-e)) < 1+F(1, r*s)
            assert (1-e)/(m-1) > e and p/e == F(m, r*s)
            n_floor = r*(22+34*s)
            assert 2*(r*s+2) < n_floor//2
            assert 2*(b**r) >= m and b**r+r-1 <= 1 << (n_floor//8)
            for t in (s, 12*s, 121*s):
                n = (56*r-46)*t+n_floor
                assert 2*n <= 336*t*(r-1)
            cases += 1
    return cases


if __name__ == "__main__":
    print("independent grid matrices", logical(), flush=True)
    print("fine triple covers and named witness controls", fine_covers(), flush=True)
    print("ordered row pairs, physical distances, raw size, minimum distance, literal evaluations",
          ordering_bounds(), flush=True)
    print("expected prices and fair-fallback inequalities", prices(), flush=True)
    print("indexed balanced evaluations, declared first-stage size, outer size, complete small draws",
          indexed_and_physical(), flush=True)
