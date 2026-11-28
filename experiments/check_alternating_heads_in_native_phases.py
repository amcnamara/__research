"""Literal, probabilistic, and unitary checks on the repeated alternating-head cycle."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
from math import comb, prod
from random import Random

import numpy as np

from alternating_heads_in_native_phases import (
    AlternatingHeadCycle, circulating_native_gates, circulating_registers, cycle_clauses,
    uniform_pulse_word, wall_count,
)
from check_sat_loss_at_five_row_junctions import clause_weight, literal_masks, loss, print_native
from check_winding_at_signed_five_row_junctions import conditional_atom
from parity_scores_at_five_row_junctions import COLD, thermal_table


BITS = (0, 1)


def contraction_and_draws():
    pads = heads_checked = draws = 0
    rng = Random(704631)
    for dec in (False, True):
        for t in (F(1), F(2, 3), COLD):
            h = thermal_table(dec, t)
            ratio = h[0] * h[3] / (h[1] * h[2])
            if t == COLD:
                assert ratio < F(1, 2**250)
            for x, y, z in product(BITS, repeat=3):
                weights = [clause_weight((x ^ s, y ^ s, z ^ r), t, dec)
                           for s, r in product(BITS, repeat=2)]
                assert prod(weights) == (h[1] * h[2])**2 * ratio**int(x == y)
                pads += 1
            law = AlternatingHeadCycle(4, dec, t)
            counts = Counter(wall_count(word) for word in product(BITS, repeat=law.k))
            assert counts == {j: 2 * comb(law.k, j) for j in range(0, law.k + 1, 2)}
            assert sum(count * law.wall_odds**j for j, count in counts.items()) == law.head_sum
            for word in product(BITS, repeat=law.k):
                actual = F(1)
                for row in law.clauses:
                    a, b, c = row
                    truth = (word[abs(a)-1] ^ (a < 0), word[abs(b)-1] ^ (b < 0), int(c < 0))
                    actual *= h[sum(truth)]
                assert actual == law.head_probability(word) * law.head_sum * law.opposite_pad_weight**8
                heads_checked += 1
            for _ in range(2):
                full = law.sample_exact(rng)
                sources = {i: full[i] for i in range(1, 13)}
                heads = tuple(sources[i] for i in range(1, 5))
                failed = conditional_atom(law.clauses, sources, full, dec, t)
                conditional_sum = (1 << (len(law.clauses) + 1)) * prod(
                    h[sum(sources[abs(v)] ^ (v < 0) for v in row)] for row in law.clauses)
                assert law.probability(full) == law.head_probability(heads) / 256 * t**failed / conditional_sum
                draws += 1
    return pads, heads_checked, draws


def literal_pulses():
    counts = [0, 0]
    rng = Random(29074)
    for dec in (False, True):
        for k in (4, 6, 10):
            clauses = cycle_clauses(k)
            anchor, _, blocks = print_native(clauses, dec)
            rows = literal_masks(row for block in blocks for row in block)
            if k == 4:
                controls = product(range(1 << k), repeat=2)
            else:
                controls = ((rng.randrange(1 << k), rng.randrange(1 << k)) for _ in range(48))
            for heads, movers in controls:
                source = heads | (rng.getrandbits(anchor - 1 - k) << k)
                bits = tuple((movers >> i) & 1 for i in range(k))
                full = uniform_pulse_word(clauses, dec, source, bits)
                extra = sum(bits[i] * (2 - ((heads >> i) & 1) - ((heads >> ((i+1) % k)) & 1))
                            for i in range(k))
                assert loss(rows, full) == len(clauses) + extra
                counts[0] += len(rows)
            # The four leaf roles in the linear-depth construction may all be live.
            # A left/right pulse selects one literal row per edge. Check all its local signs.
            stride = 7 if dec else 5
            for block_index, (source_row, block) in enumerate(zip(clauses[:4], blocks[:4])):
                for port, row_number in ((0, 0), (1, stride+1)):
                    row = block[row_number]
                    mediator = anchor + 1 + block_index * (10+3*dec)
                    assert set(map(abs, row)) == {
                        abs(source_row[port]), mediator, anchor if port == 0 else mediator + (4 if dec else 3)}
                    for bit, active in product(BITS, repeat=2):
                        word = (bit << (abs(source_row[port])-1)) | (active << (mediator-1))
                        value = loss(literal_masks([row]), word)
                        correction = active * int(source_row[port] > 0)
                        assert value ^ correction == active * bit
                        counts[1] += 1
    return tuple(counts)


def cut_circuit():
    atoms = 0
    for k in (4, 6, 8, 10, 12):
        words = np.arange(1 << k)
        walls = np.array([wall_count(tuple((int(x) >> i) & 1 for i in range(k))) for x in words])
        state = np.exp(-1j * np.pi / 4 * (k - walls)) / np.sqrt(1 << k)
        for i in range(k):
            state = np.cos(np.pi/8) * state - 1j * np.sin(np.pi/8) * state[words ^ (1 << i)]
        probs = abs(state)**2
        assert abs(sum(probs) - 1) < 1e-12 and abs(probs @ walls - k/4) < 1e-12
        atoms += len(words)
    return atoms


def disjoint_cones():
    comparisons = 0
    for k in (4, 8, 12, 24):
        clauses = cycle_clauses(k)
        start_clause = max(abs(v) for row in clauses for v in row) + 1
        graph = defaultdict(set)
        for j, row in enumerate(clauses, start=start_clause):
            for v in map(abs, row):
                graph[v].add(j)
                graph[j].add(v)
        balls = [{i} for i in range(1, k+1)]
        for p in range(1, k//2 + 1):
            balls = [ball.union(*(graph[v] for v in ball)) for ball in balls]
            a = k // (p+1)
            coverage = Counter()
            for shift in range(k):
                seen = set()
                for j in range(a):
                    i = (shift + j*(p+1)) % k
                    assert seen.isdisjoint(balls[i])
                    seen.update(balls[i])
                    coverage[i] += 1
                    comparisons += 1
            assert coverage == dict.fromkeys(range(k), a)
    return comparisons


def edited_hamming_tails():
    checks = 0
    for k in (4, 6, 8, 10):
        for p in (1, 2):
            a = k // (p + 1)
            for numerator in (1, 2):
                # A biased, locally dependent, translation-invariant control law.
                counts = Counter()
                for raw in product(BITS, repeat=k):
                    heads = [int(sum(raw[(i+j) % k] for j in range(p+1)) > p//2) for i in range(k)]
                    errors = sum(bit != i % 2 for i, bit in enumerate(heads))
                    counts[errors] += numerator**sum(raw) * (3-numerator)**(k-sum(raw))
                for u in (F(1, 2), F(3, 4)):
                    moment = sum(n * u**(a*j) for j, n in counts.items()) / 3**k
                    assert moment <= ((1 + u**k)/2)**a
                    checks += 1
                for edits in range(k//2):
                    hit = F(sum(n for j, n in counts.items() if j <= edits), 3**k)
                    entropy = F(k**k, 2**k * edits**edits * (k-edits)**(k-edits))
                    assert hit**k <= entropy**a
                    checks += 1
    return checks


def circulating_control():
    routings = masses = 0
    for k in (4, 6):
        changes_law = defaultdict(F)
        odds = F(2, 5)
        for changes in product(BITS, repeat=k):
            if sum(changes) % 2:
                continue
            weighted = odds**(k - sum(changes))
            for start in range(k):
                marks = tuple(int(i == start) for i in range(k))
                for coin in BITS:
                    values = tuple(coin if i == start else i % 2 for i in range(k))
                    out = circulating_registers(marks, values, changes)
                    assert out[start] == coin
                    assert tuple(out[i] ^ out[(i+1) % k] for i in range(k)) == changes
                    changes_law[out] += weighted / (2*k)
                    routings += 1
        total = sum(changes_law.values())
        for word in product(BITS, repeat=k):
            assert changes_law[word] / total == odds**wall_count(word) / ((1+odds)**k+(1-odds)**k)
            masses += 1
    # Normalize the unconditioned proposal as well, including every incorrect mark count and parity.
    k = 4
    q = defaultdict(F)
    for tags, coins, changes in product(product(BITS, repeat=k), repeat=3):
        q[circulating_registers(tags, coins, changes)] += (
            F(3**(k-sum(tags)), 4**k * 2**k) * F(2**(k-sum(changes)) * 5**sum(changes), 7**k))
    good = F(3, 4)**3 * (1 + F(3, 7)**4) / 2
    assert sum(q.values()) == 1
    for word, actual in q.items():
        target = odds**wall_count(word) / ((1+odds)**k+(1-odds)**k)
        assert actual >= good * target
        masses += 1
    return routings, masses


def microscopic_gate_check():
    """Evolve the literal row phases exactly over Z[exp(i*pi/4)] on the prepared subspace."""
    k = 4
    clauses = cycle_clauses(k)
    copies = (k-1).bit_length()
    gates = tuple(circulating_native_gates(k))
    assert sum(g[0] == "row" for g in gates) == 33*k+3
    norm = 1 << (k * sum(g[0] == "H" for g in gates) // 2)
    zero = (0, 0, 0, 0)
    rng = Random(180942)
    checked = 0

    def rotate(amplitude, power):
        result = [0] * 4
        for j, coefficient in enumerate(amplitude):
            exponent = (j+power) % 8
            result[exponent % 4] = coefficient if exponent < 4 else -coefficient
        return tuple(result)

    for dec in (False, True):
        anchor, _, blocks = print_native(clauses, dec)
        active = {i+1: i for i in range(k)}
        for i in range(k):
            for leaf in range(1, 5):
                block = i * 4 * copies + leaf - 1
                active[anchor + block*(10+3*dec) + 1] = leaf*k + i
        masks = {}
        for leaf in range(1, 5):
            for port, row_index in ((0, 0), (1, 6+2*dec)):
                rows = []
                for i in range(k):
                    row = blocks[i*4*copies + leaf-1][row_index]
                    assert all(v > 0 for v in row if abs(v) not in active)
                    rows.append(tuple((1 if v > 0 else -1) * (1+active[abs(v)])
                                      for v in row if abs(v) in active))
                masks[leaf, port] = literal_masks(rows)
        for _ in range(5):
            marks, values, changes = [tuple(rng.randrange(2) for _ in range(k)) for _ in range(3)]
            initial = sum(bit << (r*k+i) for r, data in enumerate((marks, values, changes), 1)
                          for i, bit in enumerate(data))
            state = {initial: (1, 0, 0, 0)}
            for gate, role, *parameter in gates:
                if gate == "H":
                    for i in range(k):
                        bit = 1 << (role*k+i)
                        updated = {}
                        for word, amp in state.items():
                            for dest, sign in ((word & ~bit, 1), (word | bit, -1 if word & bit else 1)):
                                old = updated.get(dest, zero)
                                updated[dest] = tuple(x + sign*y for x, y in zip(old, amp))
                        state = {w: v for w, v in updated.items() if v != zero}
                elif gate == "row":
                    state = {w: rotate(v, 4*loss(masks[role, parameter[0]], w)) for w, v in state.items()}
                else:
                    bank = ((1 << k)-1) << (role*k)
                    state = {w: rotate(v, parameter[0]*(w & bank).bit_count()) for w, v in state.items()}
            heads = circulating_registers(marks, values, changes)
            expected = initial ^ (sum(changes) % 2 * ((1 << k)-1) << (2*k))
            expected |= sum(bit << i for i, bit in enumerate(heads))
            assert state == {expected: (norm, 0, 0, 0)}
            checked += 1
    return checked, 33*k+3


if __name__ == "__main__":
    print("pad contractions, head atoms, complete native draws", *contraction_and_draws())
    print("literal uniform-pulse rows, addressed pair entries", *literal_pulses())
    print("source cut-circuit amplitudes", cut_circuit())
    print("disjoint translated cones, edited-tail checks", disjoint_cones(), edited_hamming_tails())
    print("tagged routes, dominated head atoms", *circulating_control())
    print("complete printed circuits and native cost layers per circuit", *microscopic_gate_check())
