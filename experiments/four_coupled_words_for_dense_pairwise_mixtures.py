"""Exact four-row comparisons on heterogeneous triples, including hard pair factors."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import prod
from random import Random

EVEN = (0, 3, 5, 6)
WORDS = tuple(range(8))


def reflect(rows, bits):
    # D fixes constant spin columns and negates balanced columns.
    flips = 0
    for site in range(bits):
        count = sum((row >> site) & 1 for row in rows)
        assert count in (0, 2, 4)
        if count == 2:
            flips |= 1 << site
    return tuple(row ^ flips for row in rows)


def local_coupling(pdist, activation):
    law = Counter()
    for word, mass in enumerate(pdist):
        residual = mass - (activation/4 if word in EVEN else 0)
        assert residual >= 0
        law[(word,)*4] += residual
    rank_two = 0
    for a, b, c in product(EVEN, repeat=3):
        rows = (a, a ^ b, a ^ c, a ^ b ^ c)
        law[rows] += activation/64
        full = bool(b and c and b != c)
        out = reflect(rows, 3)
        assert all((t.bit_count() % 2 == 1) == full for t in out)
        rank_two += full
    assert rank_two == 24 and sum(law.values()) == 1
    expected = [mass + (-1 if word in EVEN else 1)*3*activation/32
                for word, mass in enumerate(pdist)]
    for j in range(4):
        bins = [Counter(), Counter()]
        for rows, mass in law.items():
            bins[0][rows[j]] += mass
            bins[1][reflect(rows, 3)[j]] += mass
        assert [bins[0][i] for i in WORDS] == pdist
        assert [bins[1][i] for i in WORDS] == expected
    return law, expected


def normalize(weights):
    z = sum(weights)
    return [F(w, z) for w in weights]


def signatures(rows, bits):
    cols = [tuple((row >> i) & 1 for row in rows) for i in range(bits)]
    return ([sum(col) for col in cols],
            [sum(x*y for x, y in zip(l, r)) for l, r in combinations(cols, 2)])


def coupled_sets(pdist, law):
    checks = 0
    for subset in range(256):
        hit = sum(q for w, q in enumerate(pdist) if subset & (1 << w))
        joint = sum(q for rows, q in law.items() if all(subset & (1 << w) for w in rows))
        assert joint >= hit**4
        checks += 1
    return checks


def group_sets():
    # Every subset of E x E, identified with four independent binary coordinates.
    size = 16
    powers = 1 << size
    intersections = [0]*powers
    for step in range(size):
        shifted = [0]*powers
        for group in range(1, powers):
            bit = group & -group
            flag = (bit.bit_length()-1) ^ step
            shifted[group] = shifted[group ^ bit] | (1 << flag)
            intersections[group] += (group & shifted[group]).bit_count()**2
    for group, count in enumerate(intersections):
        assert size*count >= group.bit_count()**4
    return powers


def dense_laws():
    rng = Random(3639)
    laws = []
    for model in range(20):
        fields = [[rng.randrange(1, 12) for _ in range(2)] for i in range(6)]
        pairs = {(i, j): [rng.randrange(1, 12) for _ in range(4)] for i, j in combinations(range(6), 2)}
        if model % 4 == 0:
            pairs[0, 5][2] = 0
        potential = []
        for word in range(64):
            bits = [(word >> i) & 1 for i in range(6)]
            potential.append(prod(row[x] for row, x in zip(fields, bits))
                             * prod(tab[2*bits[i]+bits[j]] for (i, j), tab in pairs.items()))
        laws.append(potential)
    return laws


def two_triple_controls(first, second, p, u):
    inputs, outputs = Counter(), Counter()
    pairwise = dense_laws()
    group_count = identities = 0
    for left, pl in first.items():
        for right, pr in second.items():
            before = tuple(l + 8*r for l, r in zip(left, right))
            after = reflect(before, 6)
            assert after == tuple(l + 8*r for l, r in zip(reflect(left, 3), reflect(right, 3)))
            assert signatures(before, 6) == signatures(after, 6)
            for weights in pairwise:
                assert prod(weights[w] for w in before) == prod(weights[w] for w in after)
                identities += 1
            inputs[sum(1 << w for w in set(before))] += pl*pr
            outputs[sum(1 << w for w in set(after))] += pl*pr
            group_count += 1

    levels = 0
    for weights in pairwise:
        for cutoff in sorted(set(weights))[::8]:
            if cutoff == 0:
                continue
            event = sum(1 << i for i, val in enumerate(weights) if val >= cutoff)
            px = sum(prob for i, prob in enumerate(p) if event & 1 << i)
            uy = sum(prob for i, prob in enumerate(u) if event & 1 << i)
            all_inputs = sum(prob for support, prob in inputs.items() if support & ~event == 0)
            any_outputs = sum(prob for support, prob in outputs.items() if support & event)
            assert px**4 <= all_inputs <= any_outputs <= 4*uy
            levels += 1
    return group_count, identities, levels


def conditioning_menu(tables):
    r = len(tables)
    noise = F(1, 2*r)
    conditional = []
    for table in tables:
        label = [sum(table[2*j+b] for j in range(4)) for b in (0, 1)]
        pair = [[table[2*j+b]/label[b] for j in range(4)] for b in (0, 1)]
        conditional.append((label, pair))
    second = F(0)
    for words in product(WORDS, repeat=r):
        target = prod(tab[w] for tab, w in zip(tables, words))
        hard = soft = F(0)
        for labels in product(range(2), repeat=r):
            marginal = prod(label[b]*pair[b][w//2] for (label, pair), b, w
                            in zip(conditional, labels, words))
            if all(b == w % 2 for b, w in zip(labels, words)):
                hard += marginal
            soft += marginal*prod((1-noise if b == w%2 else noise) for b, w in zip(labels, words))
        assert hard == target and soft >= (1-noise)**r * target
        second += target**2/soft
    assert 1 <= second <= 2
    return 8**r, second


if __name__ == "__main__":
    ps = [normalize([13, 2, 3, 11, 2, 8, 9, 4]), normalize([7, 4, 2, 13, 1, 12, 8, 5])]
    masks = (F(1, 4), F(2, 7))
    models = [local_coupling(p, a) for p, a in zip(ps, masks)]
    one = sum(coupled_sets(p, law) for p, (law, u) in zip(ps, models))
    all_sets = group_sets()
    different = [p*q for q in ps[1] for p in ps[0]]
    shifted = [p*q for q in models[1][1] for p in models[0][1]]
    packs, pairs, levels = two_triple_controls(models[0][0], models[1][0], different, shifted)
    menu, moment = conditioning_menu([ps[0], ps[1], ps[0]])
    print(f"Verified {one:,} weighted same-set events and {all_sets:,} two-block parallelogram counts.")
    print(f"Checked {packs:,} six-bit reflections, {pairs:,} complete-graph products and {levels} threshold events.")
    print(f"Exact and positive eight-chart menus matched {menu} atoms; positive-menu moment {float(moment):.8f}.")
