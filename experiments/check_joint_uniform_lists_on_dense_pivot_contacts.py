"""Single observed corners, distributed noise, balanced list repair and both native verifiers."""

from collections import Counter
from fractions import Fraction as Q
from itertools import product
from random import Random

import networkx as nx

from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import literal_score, transformed
from check_uniform_component_transports import EDGES, H0, FOUR_SITE, signed_cube_row
from learning_uniform_lists_from_single_contact_pivots import (
    DenseCorners, SingleContactSource, in_corner, physical_list_word,
)


def field_source(q, n, m, seed):
    """The full q by q field is the growing example. Restrictions support small signed replays."""
    assert 28 < q and all(q % j for j in range(2, int(q**.5)+1))
    assert 1 <= n <= q and 1 <= m <= q
    rng = Random(seed)
    rows, names, plant = [], {}, {}
    def sites(key, length):
        if key not in names:
            first = n*m + 1 + sum(len(group) for group in names.values())
            names[key] = tuple(range(first, first+length))
        return names[key]
    frames = {key: rng.sample(range(8), 8) for side, limit in (("a", n), ("b", m))
              for key in [(side, i) for i in range(limit)]}
    noise = set(rng.sample(list(product(range(n), range(m))), n*m//16))
    for (side, i), frame in frames.items():
        for k, site in enumerate(sites((side, i), 3)):
            plant[site] = frame[0] >> k & 1
    planted_hits = 0
    for i, j in product(range(n), range(m)):
        p = i*m+j+1
        a, b = frames["a", i], frames["b", j]
        if (i, j) in noise:
            candidates = [(s, t) for s, t in product(EDGES, repeat=2) if a[0] not in s or b[0] not in t]
        else:
            candidates = [(s, t) for s, t in product(EDGES, repeat=2)
                          if not any(x in s and y in t for x, y in zip(a, b))]
        s, t = rng.choice(candidates)
        planted_hits += sum(x in s and y in t for x, y in zip(a, b))
        pivot = 1 if a[0] in s else 0 if b[0] in t else rng.randrange(2)
        plant[p] = pivot
        for slot in range(30):
            if slot == 0:
                rows.append(signed_cube_row(p, names["a", i], s))
            elif slot == 15:
                rows.append(signed_cube_row(-p, names["b", j], t))
            else:
                r = slot if slot < 15 else slot-1
                u, v = sites((r, (i+r*j) % q), 2)
                plant[u] = plant[v] = 0
                sig = rng.randrange(1 if pivot == (slot >= 15) else 0, 4)
                rows.append((-p if slot >= 15 else p, -u if sig & 1 else u, -v if sig & 2 else v))
    assert literal_score(rows, plant) == 0
    return rows, Q(planted_hits, 8*n*m)


def honest_minimum():
    cells = 0
    for old_left, old_right in product(range(8), repeat=2):
        table = [(s, t) for s, t in product(EDGES, repeat=2) if old_left not in s or old_right not in t]
        assert len(table) == 135
        for x, y in product(range(8), repeat=2):
            p = Q(sum(x in s and y in t for s, t in table), len(table))
            if (x, y) == (old_left, old_right):
                assert p == 0
            else:
                assert p >= Q(2, 45)
            cells += 1
    threshold = (Q(3, 32) - H0 + FOUR_SITE)/(16*FOUR_SITE)
    assert Q(1, 64)+Q(1, 64) < threshold < Q(9, 250)
    return cells, threshold


def priced_score(game, tariffs, scale, word):
    left = sum(tariffs[i][word[i]] for i in range(game.n))
    right = sum(tariffs[i][word[i]] for i in range(game.n, len(word)))
    return scale*game.cost(word) + game.m*left + game.n*right


def small_game():
    rng = Random(34821)
    oracle_tests = repairs = 0
    for _ in range(24):
        values = [[(1 << rng.randrange(4), 1 << rng.randrange(4)) for j in range(3)] for i in range(2)]
        game = DenseCorners([4]*2, [4]*3, values)
        scale = 12
        tariffs = [[rng.randrange(scale+1) for _ in range(q)] for q in game.sizes]
        best = game.best_response(tariffs, scale, (0, 1))
        assert priced_score(game, tariffs, scale, best) == min(
            priced_score(game, tariffs, scale, w) for w in product(range(4), repeat=5))
        oracle_tests += 4**5
        words = [tuple(rng.randrange(q) for q in game.sizes) for _ in range(12)]
        balanced, changed = game.balance(words)
        for i, q in enumerate(game.sizes):
            assert Counter(w[i] for w in balanced) == dict.fromkeys(range(q), 3)
            assert changed[i] == sum(max(sum(w[i] == x for w in words)-3, 0) for x in range(q))
        bound = Q(sum(changed[:game.n]), len(words)*game.n)+Q(sum(changed[game.n:]), len(words)*game.m)
        assert game.joint_mass(balanced) <= game.joint_mass(words)+bound
        repairs += len(balanced)
    # Each edge has a term in x*y and unary terms. Fair marginals fix the unary terms,
    # so complement symmetrization preserves the optimum on binary alphabets.
    for q0, q1 in ((1, 1), (2, 3), (3, 2)):
        edge = [[(rng.randrange(1, 3), rng.randrange(1, 3)) for _ in range(q1)] for _ in range(q0)]
        game = DenseCorners([2]*q0, [2]*q1, edge)
        opts = []
        for w in product(range(2), repeat=q0+q1):
            opts.append(game.joint_mass((w, tuple(1-x for x in w))))
        learned = game.learn(Q(1), rng)
        assert len(learned) == 512 and game.joint_mass(learned) <= min(opts)+Q(1, 16)
        assert all(sum(w[i] for w in learned) == 256 for i in range(q0+q1))
    varying = DenseCorners((2, 4), (2,), [[(1, 3)], [(3, 3)]])
    constant = [(1, 3, 1)]*8
    balanced, changes = varying.balance(constant)
    assert changes == [4, 6, 4]
    assert varying.joint_mass(constant) == 0 and varying.joint_mass(balanced) == Q(1, 2)
    assert varying.joint_mass(varying.learn(1, rng)) == Q(1, 2)
    for c, size in enumerate(varying.sizes):
        assert Counter(w[c] for w in balanced) == dict.fromkeys(range(size), 8//size)
    # Test the sampled-shore oracle with repeated addresses. Its regret on every sample
    # is bounded by twice the largest field error along the true minimizing left word.
    game = DenseCorners((2, 4, 2, 4), (4, 2, 4), [
        [(rng.randrange(1, 1 << x), rng.randrange(1, 1 << y)) for y in (4, 2, 4)]
        for x in (2, 4, 2, 4)])
    tariffs = [[rng.randrange(13) for _ in range(size)] for size in game.sizes]
    def objective(word):
        return priced_score(game, tariffs, scale, word)
    opt = min(product(*(range(size) for size in game.sizes)), key=objective)
    sampled = 0
    for sample in product(range(game.n), repeat=3):
        candidate = game.best_response(tariffs, scale, sample)
        errors = []
        for j, size in enumerate(game.right_sizes):
            def field(i, y):
                a, b = game.entries[i][j]
                return in_corner(a, opt[i])*in_corner(b, y)
            errors.append(max(abs(Q(sum(field(i, y) for i in sample), len(sample))
                                  - Q(sum(field(i, y) for i in range(game.n)), game.n))
                              for y in range(size)))
        assert 0 <= objective(candidate)-objective(opt) <= 2*scale*game.n*sum(errors)
        sampled += 1
    return oracle_tests, repairs, sampled


def full_words():
    rng = Random(39481)
    evidence = []
    for q, n, m in ((31, 8, 11), (31, 31, 31), (67, 67, 67)):
        rows, planted = field_source(q, n, m, 1400+q+n)
        hidden, _ = transformed(rows, rng)
        source = SingleContactSource(hidden)
        pair_count = 0
        for c in source.model.sites:
            neighbors = [d for p in source.model.interaction[c] for d in source.index[p] if c < d]
            assert len(set(neighbors)) == len(neighbors)
            pair_count += len(neighbors)
        assert pair_count == 435*n*m and nx.is_connected(source.model.interaction)
        initial = list(zip(*(range(qc) for qc in source.game.sizes)))
        learned = source.game.refine(initial, 6)
        probability = source.game.joint_mass(learned)
        assert source.mean(learned) < Q(3, 32)
        score, raw = source.complete(learned)
        assert score == literal_score(hidden, raw) and 32*score < 3*len(rows)
        evidence.append((n, m, planted, probability, len(rows), score, pair_count))
        if n == 8:
            for decorated in (False, True):
                _, _, blocks = print_native(rows, decorated)
                physical, _ = transformed([row for pack in blocks for row in pack], rng)
                loss, word, mean = physical_list_word(physical, Q(1, 64), rng)
                assert loss == literal_score(physical, word) and mean < Q(3, 32)
                print("received physical clauses and losses", len(physical), loss, flush=True)
    return evidence


if __name__ == "__main__":
    print("protected noise cells and strict coincidence threshold", honest_minimum(), flush=True)
    print("exact unary prices, balanced states and sampled fields", small_game(), flush=True)
    print("single-contact cores, honest and learned joint masses, signed rows", full_words(), flush=True)
