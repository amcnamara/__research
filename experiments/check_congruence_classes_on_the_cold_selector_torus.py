"""Selector cuts, literal guarded rows, clamped odds and actual zero-work cycle transfers."""

from fractions import Fraction as F
from itertools import combinations, product
from math import gcd
from random import Random

from congruence_classes_on_the_cold_selector_torus import origin_class, pin_clause, whole_cycle
from native_loss_after_pin_reversal import trailing_rows
from sampler_cut_mixtures import mgg_edges
from transposing_a_strict_selector_majority import gate_loss
from visible_residue_selector_patterns import CROSS, cut_saving, label, move, neighbors


def graph_controls():
    rng = Random(663725)
    cuts = stars = edges_checked = 0
    for p in (3, 5, 7, 11, 15):
        m = 12
        side = m*p
        region = origin_class(side, m)
        for _ in range(12):
            changed = {v for v in region if rng.getrandbits(1)}
            linear = sum(move(v, a, 0, s, side) not in changed for v in changed
                         for a, s in product(range(2), (1, -1)))
            for mask in (27, CROSS):
                assert -cut_saving(mask, changed, side) == linear
                cuts += 1
        classes = {}
        for v in region:
            order = p//gcd(p, gcd(v[0]//m, v[1]//m))
            classes.setdefault(order, set()).add(v)
        edge_list = mgg_edges(side)
        for select in product(range(2), repeat=len(classes)):
            changed = set().union(*(g for g, b in zip(classes.values(), select) if b))
            after = [label(CROSS, divmod(i, side)) ^ (divmod(i, side) in changed)
                     for i in range(side**2)]
            before = [label(CROSS, divmod(i, side)) for i in range(side**2)]
            assert sum(after[i]^after[j] for i, j in edge_list) == sum(before[i]^before[j]
                                                                         for i, j in edge_list)
            edges_checked += len(edge_list)
            for v in product(range(side), repeat=2):
                adjacent = neighbors(v, side)
                if v not in adjacent:
                    assert sum(after[w[0]*side+w[1]] == after[v[0]*side+v[1]]
                               for w in adjacent) >= 5
                    stars += 1
        assert sum(r < side//2 for r, _ in region) >= len(region)/2
    return cuts, stars, edges_checked


def local_controls():
    # Six raw bits -4 through +1 relative to the new pin. Test every exterior on the
    # four neighboring names read by the eight affected gate words.
    thermal = F(1, 64)
    rows = trailing_rows(30)
    c = 12
    good = {(1, 0, 0, 0, 1, 0), (1, 0, 0, 1, 0, 0), (1, 0, 0, 1, 1, 0)}
    comparisons = literal_gates = 0
    for ext in product(range(2), repeat=4):
        scores = {}
        for bits in product(range(2), repeat=6):
            raw = dict(zip(range(c-6, c+4), (*ext[:2], *bits, *ext[2:])))
            pins = sum(bits[j] for j in (1, 2, 5))
            factors = []
            failed_active = 0
            for i in range(c-6, c+2):
                a, b, d = rows[i]
                t = int(i % 3 == 2)
                losses = [gate_loss(t, raw[a], (raw[b], raw[d]), g) for g in (0, 1)]
                factors.append(sum(thermal**v for v in losses))
                failed_active += t*int(not any(raw[j] for j in rows[i]))
                literal_gates += 10
            score = thermal**pins
            for f in factors:
                score *= f
            scores[bits] = score
            assert (bits in good) == (pins+failed_active == 0)
            target = (1, 0, 0, 0, 1, 0)
            if bits in good:
                assert int(not any(bits[1:4])) == int(bits == target)
        for x, y in combinations(good, 2):
            assert scores[x] <= (1+thermal)**4*scores[y]
            assert scores[y] <= (1+thermal)**4*scores[x]
            comparisons += 2
        assert all(weight <= 2*thermal*(1+thermal)**8*scores[target]
                   for bits, weight in scores.items() if bits not in good)
    return comparisons, literal_gates


def bin_log_floor(a, b):
    value = a.bit_length()-b.bit_length()
    return value - ((a < b << value) if value >= 0 else (a << -value < b))


def raw_rows():
    tested = 0
    m, side = 12, 60
    layout = trailing_rows(m)
    for r in range(m):
        for bits in product(range(2), repeat=m):
            labels = [pin_clause(side, m, r, c) for c in range(m)]
            fail = [int(not any(bits[i] for i in row)) for row in layout]
            loss = sum(fail)
            unpaid = sum((not pin)*x + clause*f for (pin, clause), x, f in zip(labels, bits, fail))
            bad = int(r == 0 and tuple(bits[j % m] for j in range(-4, 2)) == (1, 0, 0, 0, 1, 0))
            assert bad <= loss <= bad + 8*unpaid
            tested += m
    return tested


def independent_whole(side, m, force_native):
    n = side**2//2
    source = trailing_rows(n)
    count = failed = 0
    for a, b in product(range(2), repeat=2):
        table = {(a, b): (1, 0)}
        for i, row in enumerate(source):
            pin, clause = pin_clause(side, m, *divmod(i, side))
            following = {}
            for (x, y), (mass, first) in table.items():
                for z in range(2):
                    assignment = {i: x, (i+1) % n: y, (i+2) % n: z}
                    miss = int(not any(assignment[v] for v in row))
                    if x > pin or ((clause or force_native) and miss):
                        continue
                    u, v = following.get((y, z), (0, 0))
                    following[y, z] = u+mass, v+first+miss*mass
            table = following
        x, y = table.get((a, b), (0, 0))
        count += x
        failed += y
    return count, failed


def inequalities():
    lam = F(1, 2**40)
    # D0 >= 7aJ and J >= 3. Among good words only two active-pin raws can differ.
    good_envelope = (1+lam)**4*F(101, 100)**2
    # The sharper 24/21 exponent is needed at spacing 48.
    assert F(101, 100)**24 < F(1012, 1000)**21
    good_envelope = min(good_envelope, (1+lam)**4*F(1012, 1000))
    dirty_envelope = (1+lam)**8*F(101, 100)**12
    assert 1/(1+2*good_envelope+122*lam*dirty_envelope) > F(33, 100)
    assert good_envelope/(2+good_envelope) < F(34, 100)
    assert F(3295, 10000)/48**2 > F(1, 7000)
    assert F(341, 1000)/60**2+F(8, 250000) < F(1, 7000)
    assert 2 > (F(9, 8)*F(101, 100)**17*(1+lam))**2
    # 2^(1.1 n) dominates the raw count and global bridge envelope; 2 lambda
    # costs at least 335999 bits for each charged work failure at the benchmark.
    assert (2*F(101, 100)**2*(1+lam))**10 < 2**11
    assert F(335999, 250000) > F(11, 10)
    return 7


def transfers():
    inventory = []
    for m in (12, 24, 36, 48, 60):
        for p in (3, 5, 7):
            side = m*p
            n = side*side//2
            base, base_failed = whole_cycle(side, m, False)
            up, failed = whole_cycle(side, m)
            clean, zero = whole_cycle(side, m, force_native=True)
            t = p*(p+1)//2
            interior = t-(p+1)//2
            assert zero == 0 and 0 < clean < up and 0 < base <= 2**n
            # At most O(L) wrap clauses can escape the interior block rule.
            assert base_failed <= 2*side*base
            assert 3*failed >= interior*up
            assert 3*failed <= (interior+9*side)*up
            if p == 3:
                assert independent_whole(side, m, False) == (up, failed)
                assert independent_whole(side, m, True) == (clean, 0)
            inventory.append((m, p, round(float(F(failed, n*up)), 9),
                              bin_log_floor(clean, up)))
    return inventory


if __name__ == "__main__":
    print("partial cuts, strict stars and printed nonloop edges", *graph_controls(), flush=True)
    print("exterior weight ratios, local literal rows and physical enclosures",
          *local_controls(), inequalities(), flush=True)
    print("literal cyclic row controls", raw_rows(), flush=True)
    print("zero-work cyclic transfers (spacing, prime, loss fraction, perfect log2 floor)",
          transfers(), flush=True)
