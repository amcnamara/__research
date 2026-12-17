"""A packet of independent sign tables in the real private-chain print.

--print checks the two full words at the reduced field parameters.
The small high moments are exact. They test the even multiplicities,
not the asymptotic choice of tail or of the number of blocks.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from random import Random
from sys import argv
from unittest.mock import patch

import numpy as np

from paying_for_one_direction_of_a_planted_clause_test import (
    admissible, bit, folded, project, signed_pair, signs, table, tap)


def boxes(a):
    g = a @ a.swapaxes(-1, -2)
    return (g*g).sum(axis=(-1, -2))


def moments(q):
    # Tensor across two active blocks. The third block does not get a
    # table. It can still interact with the first two through the weight.
    atom = np.array([[signs(i & (1 << j)) for j in range(q*q)]
                     for i in range(1 << (q*q))]).reshape((-1, q, q))
    single = Counter(map(int, boxes(atom)))
    for x in atom:
        assert int(boxes(x)) <= q*q*np.linalg.norm(x, 2)**2+1e-7
    n = 2*q*q
    rng = Random(528+q)
    f = np.array([[rng.choice((1, -1)) for _ in range(n)] for _ in range(n)])
    both, plain = Counter(), Counter()
    for a in atom:
        cur = np.kron(np.kron(a, atom), np.ones((2, 2), dtype=int))
        both.update(map(int, boxes(cur*f)))
        plain.update(map(int, boxes(cur)))
    for p in [1, 2, 3, 5]:
        def expectation(c, size):
            return Q(sum(v*t**p for t, v in c.items()), sum(c.values())*size**(4*p))

        price = expectation(single, q)**2
        actual = expectation(both, n)
        assert actual < expectation(plain, n) == price < 1
        print("alphabet, pairs, power, coupled, product, adaptive", q, sum(both.values()),
              p, actual, price, 1)
    # If the table selects a member of the entire dictionary for free,
    # the sign can simply cancel the twisted positions.
    for a, b in zip(atom, atom[::-1]):
        v = np.kron(np.kron(a, b), np.ones((2, 2), dtype=int))
        assert boxes(v*v) == n**4


Q0, B = 4, 3
R = 1 << B
SIZE = Q0**B
DATA = list(product(range(Q0), repeat=B))
N = (2*Q0+1)*B
V = [1 << (2*Q0*B+j) for j in range(B)]


def old(x, y, tags):
    pins = sum(1 << (Q0*i+j) for i, j in enumerate(x+y))
    values = [int(tags[i, a, b]) for i, (a, b) in enumerate(zip(x, y))]
    word = pins+sum(r*s for r, s in zip(values, V))
    clauses = []
    for j in range(2*Q0*B):
        a = 1 << j
        c, d = [1 << ((j+i) % (2*Q0*B)) for i in [1, 2]]
        clauses.extend((a|c|d, (a & ~pins) | u) for u in table([c, d]))
    for i, a, b in product(range(B), range(Q0), range(Q0)):
        pair = (1 << (Q0*i+a)) | (1 << (Q0*(i+B)+b))
        clauses.append((pair|V[i], pair if tags[i, a, b] else pair|V[i]))
    assert all(d.bit_count() == 3 and f & d == f for d, f in clauses)
    assert [v for v in table(V) if all((pins|v) & d != f for d, f in clauses)] == [word-pins]
    return word, clauses, sum(s << j for j, s in enumerate(values))


def gate_cost(tags):
    # Form all ORs of each group of low letters. Per row select one
    # precomputed answer in each group and then combine with the high pin.
    total = 0
    width = Q0.bit_length()-1
    starts = list(range(0, Q0, width))
    for tag in tags:
        values = []
        for i in starts:
            group = [0]
            for j in range(i, min(Q0, i+width)):
                total += len(group)-1
                group += [a | (1 << j) for a in group]
            values.append(group)
        for a in range(Q0):
            out = 0
            for i, group in zip(starts, values):
                u = sum(int(b) << j for j, b in enumerate(tag[a, i:i+width]))
                out |= group[u]
            total += len(starts)
            assert [out >> j & 1 for j in range(Q0)] == tag[a].tolist()
        total += Q0-1
    print("gates on the table positions", total)


def check():
    rng = Random(81231)

    def sample(shape, width):
        return np.array([rng.getrandbits(width) for _ in range(int(np.prod(shape)))]).reshape(shape)
    tags = sample((B, Q0, Q0), 1)
    gate_cost(tags)
    layout = [[rng.getrandbits(N+1) for _ in range(5)] for _ in range(5)]
    x0, y0 = 21, 49
    word, clauses, _ = old(DATA[x0], DATA[y0], tags)
    for j, c in enumerate(folded(layout)):
        layout[j][2] ^= bit(c & (2*word+1)) ^ int(j == 0)
    with patch.object(tap, "PAD", 16), patch.object(
            tap, "make_source", lambda: ([], tap.X[1], 1, 8)):
        _, _, fields = tap.build(admissible(), seed=742)
    packed = [fields[tap.X[z & 7]][z >> 3] for z in range(32)]
    assert packed[1].bit_count() == 4
    # The joint menu is fixed independently of the random tables.
    fixed = Random(2126)
    menu = np.array([fixed.getrandbits(8) for _ in range(6*SIZE**2)]).reshape((6, SIZE, SIZE))
    selector = [rng.randrange(len(menu)) for _ in range(R)]
    left = sample((R, 2, SIZE), 8)
    right = sample((R, 2, SIZE), 8)
    pre = sample((2, SIZE, SIZE), 1)

    def mask(u, i, j):
        reply = pre[bit(5 & u), i, j]
        return int(left[u, reply, i] ^ right[u, reply, j] ^ menu[selector[u], i, j])

    def score(early, chosen, z):
        z = packed[z]
        return signs(z & (chosen ^ (early << 1))) if z.bit_count() == 4 else 0

    true = 0
    fake2 = 0
    differences = np.zeros((SIZE, SIZE), dtype=int)
    old_values = np.zeros_like(differences)
    for i, j in product(range(SIZE), repeat=2):
        v, rows, out = old(DATA[i], DATA[j], tags)
        assert len(rows) == len(clauses)
        old_values[i, j] = out
        w = 2*v+1
        early = bit(layout[0][0] & w)
        origin = project(folded(layout), w)
        for u, change in enumerate(table(V)):
            # The reserve is the last share of the first root coordinate.
            adjusted = [layout[0][:-1]+[layout[0][-1] ^ (2*change)]]+layout[1:]
            z = project(folded(adjusted), w)
            assert z == origin ^ bit(out & u)
            m = mask(u, i, j)
            a, b = score(early, m, z), score(early, m, z ^ 1)
            true += a
            fake2 += a+b
            differences[i, j] += a-b
    assert differences.sum() == 2*true-fake2
    denom = SIZE**2*R
    print("pins, reserved draws, columns, clauses", SIZE**2, denom, N, len(clauses))
    print("true, synthetic, absolute gap", Q(true, denom), Q(fake2, 2*denom),
          Q(int(np.abs(differences).sum()), 2*denom))

    # Directly contract all ordered selector pairs and four mask parities.
    # No sign is taken after averaging over selector pairs.
    low = 0
    high = 0
    worst = Q(0)
    for parity in [1, 11, 121, 255]:
        h = []
        for u in range(R):
            h.append(np.vectorize(lambda v, a: signs(int(v) & u)*signs(int(a) & parity))(
                old_values, menu[selector[u]]))
        for u, v in product(range(R), repeat=2):
            val = int(boxes(h[u]*h[v]))
            assert 0 <= val <= SIZE**4
            if (u ^ v).bit_count() >= 2:
                high += 1
                worst = max(worst, Q(val, SIZE**4))
            else:
                low += 1
    print("ordered box probes, large differences, worst there", low+high, high, worst)
    if "--print" not in argv:
        return
    early = bit(layout[0][0] & (2*word+1))
    chosen = mask(0, x0, y0)
    original, relabel = tap.build, tap.relabel
    seen, answers = {}, []

    def observe(h, seed):
        builder, reserved, values = original(h, seed)
        assert values == fields
        seen["cells"] = [builder.tags[i, i] for i in range(8)]
        return builder, reserved, values

    def read(v, perm):
        result = relabel(v, perm)
        diagonal = [tap.bit(result, perm[i]) for i in seen["cells"]]
        e = tap.bit(result, perm[9+tap.B+2*N+5])
        assert e == early
        answers.append(bit(chosen & sum(a << j for j, a in enumerate(diagonal)))
                       ^ (e & diagonal[1]))
        return result
    with patch.object(tap, "generator", lambda: admissible()), patch.object(
            tap, "build", observe), patch.object(tap, "relabel", read):
        signed_pair(clauses, N, word, layout, 1)
    assert len(answers) == 2 and signs(answers[0] ^ answers[1]) == score(early, chosen, 1)
    print("physical correction and endpoints", early, answers, score(early, chosen, 1))


if __name__ == "__main__":
    moments(2)
    moments(3)
    check()
