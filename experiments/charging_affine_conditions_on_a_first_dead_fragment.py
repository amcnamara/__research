"""Use actual signed clauses and actual shared names. No asymptotic fit."""

from collections import Counter
from functools import lru_cache, reduce
from itertools import product

import z3
from cutting_a_false_acceptance_without_copying_the_shared_circuit import (
    Gates,
    Graph,
    implies,
)
from reading_the_same_sat_bit_between_two_different_cuts import words
from two_genuine_negative_rows_for_a_whole_sat_proof import Permissions, public


def coefficient_projection(p, k, c):
    """One-hot small-field check of the three-digit clause interface.

    Unary tables here replace the binary arithmetic in the size proof.
    Each evaluation is computed afresh from the same coefficients.
    """
    b = next(i for i in range(2, p) if i**3 >= p)
    fixed = [
        (i, j, h)
        for i in (1, -1)
        for j in (2, -2)
        for h in (3, -3)
        if (i, j, h) != (1, 2, 3)
    ]
    n = 3

    def bank(d):
        nonlocal n
        fields = list(range(n + 1, n + d + 1))
        n += d
        return fields

    def one():
        values = bank(p)
        aux = bank(p - 3)
        fixed.append((values[0], values[1], aux[0]))
        for i in range(p - 4):
            fixed.append((-aux[i], values[i + 2], aux[i + 1]))
        fixed.append((-aux[-1], values[-2], values[-1]))
        for i, x in enumerate(values):
            fixed.extend((-x, -y, 1) for y in values[:i])
        return values

    coeffs = [one() for _ in range(c)]
    copies = [[] for _ in range(p)]
    previous = []
    for arg in range(1, k + 1):
        acc = coeffs[-1]
        for row in reversed(coeffs[:-1]):
            result = one()
            fixed.extend(
                (-x, -y, result[(arg * i + j) % p])
                for i, x in enumerate(acc)
                for j, y in enumerate(row)
            )
            acc = result
        for other in previous:
            fixed.extend((-x, -y, 1) for x, y in zip(acc, other, strict=True))
        previous.append(acc)
        digits = [bank(b) for _ in range(3)]
        for w, indicator in enumerate(acc):
            pick = [block[w // b**i % b] for i, block in enumerate(digits)]
            for i, block in enumerate(digits):
                fixed.extend((-indicator, u if u == pick[i] else -u, 1) for u in block)
            copies[w].append(tuple(-u for u in pick))

    P = Permissions(n)
    base = {public(n, cl) for cl in fixed}
    keys = [[public(n, cl) for cl in family] for family in copies]
    flat = set().union(*keys)
    assert not flat & base and len(flat) == k * p
    solver = z3.Solver()
    solver.add(P.install(base))
    bits = [z3.Bool(f"z{w}") for w in range(p)]
    for z, positions in zip(bits, keys, strict=True):
        solver.add(*(z3.Or(z, cl) for cl in P.install(positions)))
    images = set()
    for coeff in product(range(p), repeat=c):
        image = {
            sum(a * pow(t, i, p) for i, a in enumerate(coeff)) % p
            for t in range(1, k + 1)
        }
        if len(image) == k:
            images.add(sum(1 << j for j in image))
    accepted = 0
    for mask in range(1 << p):
        row = [z if mask >> w & 1 else z3.Not(z) for w, z in enumerate(bits)]
        ok = any(w & ~mask == 0 for w in images)
        assert solver.check(*row) == (z3.sat if ok else z3.unsat)
        accepted += ok
    # Release a single physical occurrence, keeping the other copies unchanged.
    for word in sorted(images)[:3]:
        iw = (word & -word).bit_length() - 1
        zeros = base | set().union(*(keys[w] for w in range(p) if not word >> w & 1))
        P.check(zeros | set(keys[iw]), False)
        P.check(zeros, True)
        count = 0
        for site in keys[iw]:
            trial = zeros | (set(keys[iw]) - {site})
            witness = z3.Solver()
            witness.add(P.install(trial))
            chosen = witness.check()
            assert chosen in (z3.sat, z3.unsat)
            count += chosen == z3.sat
        assert count > 0
    print(
        "digit projection p,k,c,n,controls,copies,images,hits",
        p,
        k,
        c,
        n,
        len(base),
        len(flat),
        len(images),
        accepted,
    )


def points(mask):
    while mask:
        site = mask & -mask
        yield site.bit_length() - 1
        mask -= site


def affine(d, y):
    """All direction spaces by reduced independent groups of vectors."""
    layer = {1}
    for i in range(d):
        m = 1 << i
        layer |= {
            space | sum(1 << (x ^ (m | z)) for x in points(space))
            for space in layer
            for z in range(m)
        }
    for space in sorted(layer):
        yield sum(1 << (x ^ y) for x in points(space))


def label_word(d=6):
    return tuple(
        sum(1 << x for x in range(1 << d) if (x & s).bit_count() % 2)
        for s in range(1, 1 << d)
    )


LABELS = label_word()
FULL = (1 << 64) - 1


@lru_cache(None)
def spectrum(W, errors):
    # Distinct representatives on W, identifying opposite signs.
    spectra = {}
    for line in LABELS:
        low = line & W
        if low and W ^ low:
            u = min(low, W ^ low)
            spectra[u] = abs(errors.bit_count() - 2 * (u & errors).bit_count())
    m = errors.bit_count()
    assert len(spectra) + 1 == W.bit_count()
    assert sum(v * v for v in spectra.values()) + m * m == m * W.bit_count()
    return tuple(spectra.items())


def refine(H, y, true_sets):
    """Construct one successful path; upper bound the entire menu at each step."""
    W = FULL
    rounds = 0
    budget = 64 // H.bit_count()
    while True:
        E = next(
            (
                W & ~g
                for g in true_sets
                if H & ~g == 0 and (W & ~g).bit_count() * 8 > W.bit_count()
            ),
            None,
        )
        if E is None:
            return W, rounds
        menu = [a for a, c in spectrum(W, E) if budget * c >= E.bit_count()]
        assert len(menu) * E.bit_count() <= budget**2 * W.bit_count()
        good = next(a if a >> y & 1 else W ^ a for a in menu if a & H in (0, H))
        assert H & ~good == 0 and 2 * good.bit_count() == W.bit_count()
        W = good
        rounds += 1
        assert 1 << rounds <= budget


def run_masks(groups):
    corners = words(4)
    fixed = list(points(corners[0]))
    masks = [0, 1, 2]
    varying = masks + fixed[:3]
    assert len(set(varying)) == 6
    d = Gates(32)
    pieces = [reduce(d.xor, (d.var(i) for i in group)) for group in groups]
    rest = d.all(d.var(i) for i in fixed[1:])
    pairs = []
    for bits in range(1 << len(groups)):
        cond = d.all(p if bits >> i & 1 else p ^ 1 for i, p in enumerate(pieces))
        left = d.meet(d.var(fixed[0]), cond)
        pairs.append(d.meet(left, rest))
    other = [d.all(d.var(i) for i in points(word)) for word in corners[1:]]
    g = Graph(d, d.any([*pairs, *other]))

    V = [z3.Bool(f"u{i}") for i in range(32)]
    src = [z3.BoolVal(False), z3.BoolVal(True)]
    for x in V:
        src.extend([x, z3.Not(x)])
    T = z3.Or([z3.And([V[i] for i in points(w)]) for w in corners])
    actual = g.eval(src)
    assert implies(z3.BoolVal(True), actual[g.out] == T)
    for q in pairs:
        assert implies(actual[q], T)
        assert all(not implies(actual[j], T) for j in g.rows[q])

    positions = {
        i: sum(1 << x for x in range(64) if x >> j & 1) for j, i in enumerate(varying)
    }
    data = [0, FULL]
    for i in range(32):
        table = positions.get(i, FULL if i == fixed[-1] else 0)
        data.extend([table, FULL ^ table])
    values = g.eval(data)
    yes = values[g.out]
    assert yes == sum(1 << x for x in range(56, 64))
    constants = {i for i in g.src if i // 2 - 1 not in varying}
    dead = {
        i for i, t in values.items() if t & ~yes == 0
    }  # local enlargement for the control
    assert set(pairs) <= dead

    def modified(allow):
        result = {}
        for i in g.labels:
            if allow(values[i]):
                result[i] = FULL
            elif i in g.rows:
                a, b = g.rows[i]
                result[i] = (result[a] | result[b]) if i & 1 else result[a] & result[b]
            else:
                result[i] = values[i] if not i & 1 or i in constants else 0
        return result

    # At 111000 every ordinary complete proof uses all three negative sources.
    y = 56
    reached = {g.out}
    for i in reversed(g.labels):
        if i in reached and i in g.rows:
            if i & 1:
                live = [j for j in g.rows[i] if values[j] >> y & 1]
                assert len(live) == 1
                reached.update(live)
            else:
                reached.update(g.rows[i])
    assert all(d.var(i) ^ 1 in reached for i in masks)
    assert pairs[0] in reached and all(j not in dead for j in g.rows[pairs[0]])
    steps = Counter()
    covered = Counter()
    for H in affine(6, y):
        m = modified(lambda t, H=H: H & ~t == 0)
        W, k = refine(H, y, values.values())
        steps[k] += 1
        rank = 6 - (H.bit_count().bit_length() - 1)
        if m[pairs[0]] >> y & 1:
            covered[rank] += 1
            approx = modified(lambda t, W=W: 8 * (W & ~t).bit_count() <= W.bit_count())
            assert approx[pairs[0]] >> y & 1
            leak = 0
            for v in values.values():
                if 8 * (W & ~v).bit_count() <= W.bit_count():
                    leak |= W & ~v
            for i in dead:
                assert W & approx[i] & ~(yes | leak) == 0
    assert min(covered) == len(groups)
    assert sum(steps.values()) == 2825
    print(
        "mask components, same three negatives, first ranks, menu depth",
        len(groups),
        sorted(covered.items()),
        sorted(steps.items()),
    )


def scan():
    """Ordered zero pivot or exhaustion by forced ones. A prior pivot remains free."""
    counts = Counter()
    # x4 is an old pivot for x0+x3, x0,...,x3 active; two size-two blocks.
    for y in range(16):
        if (y ^ (y >> 3)) & 1:
            continue
        for mask in range(1, 16):
            rhs = (mask & y).bit_count() % 2
            prior = {x for x in range(32) if ((x ^ (x >> 3) ^ (x >> 4)) & 1) == 0}
            section = {x for x in prior if (x & mask).bit_count() % 2 == rhs}
            assert len(section) * 2 == len(prior)
            fixed = 0
            pivots = 16
            recorded = 0
            for i in range(4):
                if not mask >> i & 1 or fixed >> i & 1:
                    continue
                if not y >> i & 1:
                    pivots |= 1 << i
                    break
                # Quota one. The other position is now exposed without charge.
                recorded += 1
                fixed |= 3 << (i // 2 * 2)
            section = {x for x in section if not (x ^ y) & fixed}
            active = 31 ^ pivots ^ fixed
            projected = {x & active for x in section}
            assert y in section and not y & pivots
            assert len(projected) == len(section) == 2 ** active.bit_count()
            counts[pivots != 16, recorded] += 1
    assert counts[False, 2] and counts[True, 1]
    print("retained zero pivot, further pivot and charged ones", sorted(counts.items()))


if __name__ == "__main__":
    for arg in [(7, 4, 2), (11, 5, 3)]:
        coefficient_projection(*arg)
    for partition in [[[0, 1, 2]], [[0, 1], [2]], [[0], [1], [2]]]:
        run_masks(partition)
    scan()
