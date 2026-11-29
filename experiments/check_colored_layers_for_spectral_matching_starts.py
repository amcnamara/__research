"""Finite certificates for the fixed-degree, growing signed-pair construction."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from random import Random

import numpy as np

from check_parity_scores_at_five_row_junctions import realize_source_word
from check_signed_literal_votes_on_matching_error_sources import literal_loss
from colored_layers_for_spectral_matching_starts import color_rows, layer_schedule, printed_lift
from spectral_starts_on_switched_matching_sources import SignedPairStart


def check_schedule():
    cube = np.zeros((4, 4, 4), dtype=np.int64)
    layers = Counter()
    count = loss = 0
    for h, p, kind in layer_schedule():
        degree = Counter()
        layers[h, kind] += 1
        for t, z, multiplicity in color_rows(p, kind):
            labels = tuple(2*((t >> j) & 1) + ((z >> j) & 1) for j in range(3))
            for j, label in enumerate(labels):
                degree[j, label] += multiplicity
            cube[labels] += multiplicity
            count += multiplicity
            loss += multiplicity*(h == z)
        assert len(degree) == 12 and set(degree.values()) == {24}
    assert F(loss, count) == F(5, 64)
    for j, c in product(range(3), range(2)):
        k, l = (j+1) % 3, (j+2) % 3
        assert sum((1-2*(((h >> k) ^ (h >> l)) & 1)) * layers[h, "equal"]
                   for h in range(8) if h >> j & 1 == c) == 0
    assert all(layers[0, kind] == 0 for kind in ("parity", "uniform"))
    return cube


def parity_grid(cube):
    scale = 16
    words = set()
    for v in product((-scale, scale), repeat=4):
        for j in range(4):
            for entry in range(-scale, scale+1, 2):
                words.add(v[:j]+(entry,)+v[j+1:])
    vectors = np.asarray(sorted(words), dtype=np.int64)
    sums = vectors.sum(axis=1)
    normalization = int(cube.sum()) * scale**3
    even = ((1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1))
    attained = False
    for v, own in zip(vectors, sums):
        parity = normalization - vectors @ np.tensordot(v, cube, axes=1) @ vectors.T
        distance = 12*scale - np.maximum.reduce(
            [a*own+b*sums[:, None]+c*sums[None, :] for a, b, c in even])
        margin = 24*4*scale*parity - 5*normalization*distance
        assert margin.min() >= 0
        attained |= bool(np.any((margin == 0) & (distance > 0)))
    assert len(vectors) == 496 and attained
    assert F(5, 24)*(1-F(3, 64)) > F(19, 96) > F(7, 36)
    degree = 9*1536*2048
    d = 7*degree//64
    for gap in (F(d, 64), d):
        assert F(5, 64) + F(1, degree) + F(24)/(gap-2)**2 < F(3, 32)
    # Strong random-lift bound for a larger number of arbitrary signs per site.
    eps = F(1, 512)
    assert F(5, 64) + eps + 24*eps**2/(F(7, 64)-2*eps)**2 < F(3, 32)
    assert F(7, 64)-F(1, 512)-eps-F(1, 96) > F(3, 32)
    return len(vectors)**3


def pin_optima(model):
    results = []
    for j, c in product(range(3), range(2)):
        pinned, left, right = (model.shores[(j+k) % 3] for k in range(3))
        center = model.vote ^ (-c)
        repair = model.repair
        live = (1 << repair.size) - 1
        fixed = 0
        for i in pinned:
            bit = (center >> i) & 1
            fixed |= bit << i
            live &= ~repair.satisfied[i][bit]
        best = repair.size + 1
        for bits in product(range(2), repeat=len(left)):
            rows = live
            word = fixed
            for i, bit in zip(left, bits):
                word |= bit << i
                rows &= ~repair.satisfied[i][bit]
            value = 0
            for i in right:
                costs = [(rows & repair.satisfied[i][1-b]).bit_count() for b in range(2)]
                value += min(costs)
                word |= int(costs[1] < costs[0]) << i
            if value < best:
                best, witness = value, word
        assert literal_loss(repair.rows, witness) == best
        results.append(best)
    return tuple(results)


def link_cuts(model, names, copies, source, marks):
    clean = model.blocks[0].copy()
    # In these controls type 011 enters mask 000 and type 100 leaves it.
    for index in marks:
        original = [abs(lit)-1 for lit in source[index]]
        typ = sum(((i//copies % 4) >> 1) << j for j, i in enumerate(original))
        assert typ in (3, 4)
        for a, b in combinations((names[i]-1 for i in original), 2):
            clean[a, b] += 1 if typ == 4 else -1
            clean[b, a] = clean[a, b]
    d = 7*model.repair.degree//64
    assert clean.min() >= 0 and set(clean.sum(axis=1)) == {2*d}
    checked = 0
    for j, k in combinations(range(3), 2):
        for t, u, z in product(range(2), repeat=3):
            left = [names[(4*j+2*t+z)*copies+i]-1 for i in range(copies)]
            right = [names[(4*k+2*u+z)*copies+i]-1 for i in range(copies)]
            edges = clean[np.ix_(left, right)]
            assert set(edges.sum(axis=0)) == set(edges.sum(axis=1)) == {d//2}
            for bits in product(range(2), repeat=2*copies):
                if not 0 < sum(bits) <= copies:
                    continue
                cut = sum(edges[a, b] for a, b in product(range(copies), repeat=2)
                          if bits[a] != bits[copies+b])
                assert 16*cut >= d*sum(bits)
                checked += 1
    return checked


def change_signs(model, rng):
    repair = model.repair
    limit = repair.degree//512 - 1
    used = [0]*len(repair.names)
    received = list(repair.rows)
    count = 0
    for index, row in enumerate(received):
        sites = [abs(lit)-1 for lit in row]
        if any(used[i] == limit for i in sites):
            continue
        currently_zero = all(((model.vote >> i) & 1) == (lit < 0) for i, lit in zip(sites, row))
        received[index] = tuple(-(i+1) if ((model.vote >> i) & 1) ^ currently_zero else i+1
                                for i in sites)
        for i in sites:
            used[i] += 1
        count += 1
    fresh = SignedPairStart(received, rng)
    assert max(used) == limit and model.vote == fresh.vote
    words = tuple(fresh.starts(fresh.centered_power_signs(0, 12)))
    value, word = min((fresh.repair.ordinary_loss(w), w) for w in words)
    assert literal_loss(received, word) == value and 32*value < 3*len(received)
    return count, value


def signed_fixtures():
    rng = Random(44395)
    facts = []
    native = cut_checks = 0
    for copies in (1, 2):
        size = 12*copies
        names = list(range(1, size+1))
        rng.shuffle(names)
        received_rhs = order = None
        for balanced, (source, switch, marks) in enumerate(printed_lift(copies, rng)):
            # Keep the same renaming for both sources. Change literal order independently.
            received = [tuple(rng.sample([names[abs(v)-1]*(1 if v > 0 else -1)
                                          for v in row], 3)) for row in source]
            if order is None:
                order = list(range(len(received)))
                rng.shuffle(order)
            received = [received[i] for i in order]
            model = SignedPairStart(received, rng)
            repair = model.repair
            assert repair.degree == 13824 and repair.size == 55296*copies
            plant = sum(((switch >> i) & 1) << (name-1) for i, name in enumerate(names))
            marked = set(marks)
            assert repair.syndrome(plant) == sum(1 << j for j, i in enumerate(order) if i in marked)
            assert repair.ordinary_loss(plant) == 0
            rhs = repair.right
            if received_rhs is None:
                received_rhs = rhs
            assert rhs == received_rhs
            assert repair.passing_word(rng) is None
            if balanced:
                _, direction = list(model.directions(0, True))[-1]
                optimum = pin_optima(model)
                assert all(32*k >= 3*repair.size for k in optimum)
                power_words = tuple(model.starts(model.centered_power_signs(0, 12)))
                assert set(power_words) == set(model.starts(direction))
                _, positive = list(model.directions(0, False))[-1]
                assert all(32*repair.ordinary_loss(w) >= 3*len(received) for w in model.starts(positive))
                cut_checks += link_cuts(model, names, copies, source, marks)
                corruption = change_signs(model, rng)
            else:
                _, direction = list(model.directions(7, False))[-1]
                optimum = ()
                corruption = ()
            score, word = min((repair.ordinary_loss(w), w) for w in model.starts(direction))
            assert literal_loss(received, word) == score and 32*score < 3*len(received)
            if copies == 1:
                for decorated in (False, True):
                    native += realize_source_word(received, word, decorated)
            facts.append((copies, balanced, len(marks), score, optimum, corruption))
    return facts, cut_checks, native


if __name__ == "__main__":
    print("integer parity-grid triples", parity_grid(check_schedule()), flush=True)
    print("named lifts, spectral losses, six pinned optima, extra sign changes, link cuts and native rows",
          *signed_fixtures(), flush=True)
