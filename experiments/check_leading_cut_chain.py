"""Check signed-chain row layouts, parity-conditioned loss laws and second-order exchange terms."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import log
from random import Random
from types import SimpleNamespace

from check_physical_gate_graph import holds
from check_xor_output_parity_path import small
from crossed_control_rows_on_the_xor_path import CONTROLS, PrintedXorRing
from leading_cut_chain import ChainOrder, chain_partition
from sampling_bounded_opposition_cycles import matching_cycles
from second_order_spacer_fields import (PAIR_LINEAR, SPACED_QUADRATIC, local_remainder,
                                       log_coefficients, pair_quadratic)


BITS = (0, 1)


def printed(rng):
    positions = queries = 0
    for c, a, n in product((2, 3), (3, 5), (2, 3, 4)):
        signs = [rng.randrange(2) for _ in range(n-1)]
        k = 6*n
        work = (k*c+4)*a
        ring = SimpleNamespace(sites=k, work=work, repeats=a, equalities=2*work+6, total=3*work+7)
        order = ChainOrder(ring, signs, c)
        first, last = order.matchings()
        _, _, masks = matching_cycles(k, first, last)
        assert len(masks) == n and all(m.bit_count() == 3 for m in masks)
        for coupled, marked in product(BITS, repeat=2):
            arr = [order.original(i, coupled=coupled, marked=marked) for i in range(ring.total)]
            assert sorted(arr) == list(range(ring.total))
            for b in range(order.blocks):
                jobs = [j for j in range(6) if arr[6*b+j] < work]
                assert jobs == [0, (1 if coupled else 3) if b < order.pair_blocks else (2 if marked else 3)]
            positions += len(arr)
    signs = (0, 1, 0, 1, 1)
    ring = PrintedXorRing(6*(len(signs)+1), 200000, 190)
    layout = ChainOrder(ring, signs)
    for b in range(layout.pair_blocks):
        # Check every pair in the first signed link, then sample the other links separately.
        if b >= 2*CONTROLS**2:
            break
        group, within = divmod(b, CONTROLS**2)
        i, j = divmod(within, CONTROLS)
        e, f = layout.pairs[group]
        assert divmod(layout.original(6*b), ring.repeats) == (e*CONTROLS+i, j)
        assert divmod(layout.original(6*b+1), ring.repeats) == (f*CONTROLS+j, i)
    for site in layout.marks:
        for i in range(CONTROLS):
            pos = 6*(layout.pair_blocks+(site//6)*CONTROLS+i)
            a, b = layout.original(pos), layout.original(pos+2)
            assert a+1 == b and ring.row(a) == ring.row(b)
            assert layout.original(pos+1) >= ring.work
            queries += 1
    for lo, hi in zip((0, 6*layout.blocks, 3*ring.work), (6*layout.blocks, 3*ring.work, ring.total)):
        for pos in (lo, hi-1, *(rng.randrange(lo, hi) for _ in range(80))):
            assert ring.row(layout.original(pos))
            queries += 1
    assert len(ring.row(layout.original(layout.demand_after))) == 1
    return positions, 2*CONTROLS**2, queries, ring.total


def native_loss_laws():
    body, literal = small(2, {})
    indexed = dict(zip(body.stage.base.letters, literal))
    rows = [indexed[0, j] for j in range(21)]
    tables, count = {}, 0
    for phase, left, right in product(BITS, repeat=3):
        copy = Counter()
        for work in product(BITS, repeat=5):
            bits = {1: left, 2: right, 3: phase} | dict(zip(body.work_ids[0], work))
            v = sum(1-holds(row, bits) for row in rows)
            copy[work[0], v] += 1
        total = {(0, 0): 1}
        for _ in range(24):
            nxt = Counter()
            for (z, loss), amount in total.items():
                for (y, delta), ways in copy.items():
                    nxt[z^y, loss+delta] += amount*ways
            total = nxt
        for z in BITS:
            law = {v: w for (bit, v), w in total.items() if bit == z}
            assert sum(law.values()) == 2**119
            assert tables.setdefault((phase, z), law) == law
            count += len(law)
    lam = F(1, 2**96)
    bonuses = []
    for b in BITS:
        laws = []
        for z in BITS:
            weights = {v: w*lam**v for v, w in tables[b, z].items()}
            norm = sum(weights.values())
            laws.append({v: w/norm for v, w in weights.items()})
        gamma = sum(v*w for v, w in laws[1].items())-sum(v*w for v, w in laws[0].items())
        assert F(1, 2) < gamma < 2
        bonuses.append(float(pair_quadratic(laws, 200000)))
    return count, bonuses


def coupled_macro():
    """Average actual explicit color coefficients over two dependent controls per work site."""
    words = tuple(product(BITS, repeat=2))
    mass = ((4, 3, 2, 1), (1, 2, 3, 4))
    local = []
    for ws in mass:
        loss = Counter()
        for work, w in zip(words, ws):
            loss[2-sum(work)] += F(w, 10)
        local.append(loss)
    repeats = 4
    linear, quadratic = {}, {}
    for u, v in product(BITS, repeat=2):
        differences = []
        for paired in BITS:
            first = second = first_square = F(0)
            for (i, x), (j, y) in product(enumerate(words), repeat=2):
                p = F(mass[u][i]*mass[v][j], 100)
                letters = []
                for a, b in product(x, y):
                    letters += [a, b, 1, 1, 1, 1] if paired else [a, 1, 1, b, 1, 1]
                for t in (*x, *y):
                    letters += [t, 1, 1]*(repeats-2)
                f, s = log_coefficients(letters)
                first += p*f
                second += p*s
                first_square += p*f**2
            differences.append((first, second+(first_square-first**2)/2))
        linear[u, v], quadratic[u, v] = (b-a for a, b in zip(*differences))
    signs = lambda m: m[0, 0]+m[1, 1]-m[0, 1]-m[1, 0]
    gap = sum(v*(local[1][v]-local[0][v]) for v in local[0])
    assert signs(linear) == PAIR_LINEAR*gap**2
    assert signs(quadratic) == pair_quadratic(local, repeats)
    return 2*4*16, signs(linear), signs(quadratic)


def chain_laws():
    pins = partitions = 0
    q, p, field = F(4, 3), F(7, 5), F(5, 4)
    for n in range(3, 8):
        for signs in product(BITS, repeat=n-1):
            for pair, unary in ((q, 1), (p, field)):
                scores = {}
                for word in product(BITS, repeat=n):
                    success = sum(word[j]^word[j+1] == s for j, s in enumerate(signs))
                    scores[word] = pair**success*unary**sum(word)
                assert sum(scores.values()) == chain_partition(signs, pair, unary)
                partitions += 1
                for word in scores:
                    for i in range(1, n-1):
                        if word[i] or (word[i-1]^signs[i-1]) == (word[i+1]^signs[i]):
                            continue
                        other = word[:i]+(1,)+word[i+1:]
                        assert scores[other] == scores[word]*unary
                        pins += 1
    logs = []
    for n in (16, 64, 256):
        signs = tuple(i%2 for i in range(n-1))
        moment = (chain_partition(signs, q)*chain_partition(signs, p*p/q, field**2)
                  /chain_partition(signs, p, field)**2)
        logs.append(log(moment)/n)
    return partitions, pins, logs


def quadratic_control():
    messages = 0
    for t, u in product((F(1, 7), F(7, 9), F(1), F(9, 7), F(7)),
                        (F(1, 49), F(2, 3), F(1), F(3, 2), F(49))):
        actual = abs(t*u/(1+t*u)-u/(u+t))
        assert actual <= abs(t-1)/(t+1)
        messages += 1
    for j in (190, 195, 200):
        theta, _, _, error = local_remainder(200000, j, j)
        n = 1 << (50*j)
        assert n*theta**4 > 2**(9*j) and n*error**2 < F(1, 2**(8*j))
    return messages, 3


if __name__ == "__main__":
    print("indexed permutations, crossed pairs, marked and original queries, physical inventory",
          printed(Random(5802)), flush=True)
    print("24-copy loss histogram entries and both illustrative quadratic bonuses", native_loss_laws(), flush=True)
    print("explicit work-word sums, first and second signed coefficient", coupled_macro(), flush=True)
    print("rational chain partitions, exact tied-neighbor odds, scaled-control log moments per spin",
          chain_laws(), flush=True)
    print("quadratic-chain suffix transitions and growing-strength separations", quadratic_control(), flush=True)
    theta, zeta, delta, error = local_remainder(200000, 190, 190)
    assert 6*error <= SPACED_QUADRATIC*theta**2/8 and 6*delta/(1-4*zeta) < F(1, 4)
    print("original-strength finite error and exterior bounds passed", flush=True)
