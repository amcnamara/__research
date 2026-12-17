"""All constant displacements at one signed two-word control.

One low-degree functional per address and endpoint. Verify the residual
of every shuffled clause simultaneously for all 32 proposals and both
endpoint choices. Test a fixed-point-free affine update on the same data.
The loss inequality in this reduced example has constant weight.
"""
from collections import Counter, defaultdict
from itertools import combinations, product
from random import Random
from unittest.mock import patch

from checking_the_old_clauses_under_every_proposed_power_address import (
    PAIRS, SYN, symbolic, check, fold,
)
from lifting_a_hidden_flat_in_the_address_sign_test import (
    units, support, linear, kernel, dot,
)
from pricing_a_genuine_address_by_public_quadratic_derivatives import (
    early, late, source,
)


def matching(xs):
    if not xs:
        yield ()
        return
    i, *rest = xs
    for j in rest:
        for more in matching([k for k in rest if k != j]):
            yield ((i, j), *more)


def parity_core():
    """Incidence between duads and perfect matchings, with one subdivision."""
    pairs = list(combinations(range(6), 2))
    links = [(pairs.index(pair), 15+j) for j, m in enumerate(matching(range(6)))
             for pair in m]
    a, b = links.pop()
    links.extend([(a, 30), (b, 30)])
    incidence = [(1 << i) | (1 << j) for i, j in links]
    cycles = kernel(incidence)
    assert len(links) == 46 and len(cycles) == 16
    stars = [sum(dot(c, u) << j for j, c in enumerate(incidence)) for u in units(31)]
    assert [t.bit_count() for t in stars] == [3]*30+[2]
    return incidence, cycles, stars


def gram(incidence, cycles, stars):
    """Compute the whole order-three moment matrix as signed blocks.

    Cuts of size <=6 are exactly differences of same-syndrome triples
    (allowing fewer edges). The smaller shore must have size <31/3, so
    the three smaller shores in a same-syndrome triangle sum to zero.
    """
    classes = defaultdict(list)
    for d in range(4):
        for ids in combinations(range(46), d):
            z = sum(1 << i for i in ids)
            classes[tuple(dot(c, z) for c in cycles)].append(z)
    graph = [[] for _ in stars]
    for j, link in enumerate(incidence):
        x, y = support(link)
        graph[x].append((y, 1 << j))
        graph[y].append((x, 1 << j))

    def shore(z):
        label, pending = {0: 0}, [0]
        while pending:
            x = pending.pop()
            for y, e in graph[x]:
                t = label[x] ^ int(bool(z & e))
                if y not in label:
                    label[y] = t
                    pending.append(y)
                assert label[y] == t
        assert len(label) == 31
        p = sum(v << i for i, v in label.items())
        if p.bit_count() > 15:
            p ^= (1 << 31) - 1
        assert linear(stars, p) == z and 3*p.bit_count() < 31
        return p

    cuts = {0: 0}
    for block in classes.values():
        for x, y in combinations(block, 2):
            z = x ^ y
            if z not in cuts:
                cuts[z] = shore(z)
        # Moment depends on the difference only. Each block is w w^T.
        for x, y in combinations(block, 2):
            assert cuts[x ^ y] == cuts[x ^ block[0]] ^ cuts[y ^ block[0]]
    assert all(cuts[s] == 1 << i for i, s in enumerate(stars))
    assert not set(units(46)) & set(cuts)
    print("PSD", sum(map(len, classes.values())), "rank", len(classes),
          "short cuts", sorted(Counter(t.bit_count() for t in cuts.values()).items()),
          flush=True)
    return {x: 1-2*(v >> 30) for x, v in cuts.items()}


# 1 is the switch, 2 is the mask. Positions 3, 6, ... are the bits
# being masked, each followed by two separate product outputs.
E = [3+6*i for i in range(46)]
R = [i+3 for i in E]
T = [3+6*46+3*j for j in range(25)]
N = T[-1]+2
PAD = 1 << 14
OFFSET = 8+early.B


def encode(stars, moment):
    old, residual = [], []
    for v, mask in enumerate(stars):
        ids = list(support(mask))
        row = [E[i] for i in ids] + ([1] if v == 30 else [])
        for a in (1, 2, 4, 7):  # exclude odd assignments
            c = tuple(j*(-1 if a >> i & 1 else 1) for i, j in enumerate(row))
            old.append(c)
            if v == 30 and a & 4 == 0:
                continue
            r = tuple((i+1)*(-1 if a >> j & 1 else 1) for j, i in enumerate(ids))
            # Fourier expansion of 2^arity times this clause's violation.
            cost = sum((-1)**dot(w, a) * moment.get(linear([1 << i for i in ids], w), 0)
                       for w in range(1 << len(ids)))
            assert cost == 0
            residual.append(r)
    assert len(residual) == len(set(residual)) == 122
    assert linear(stars, (1 << 31)-1) == 0  # odd charge rules out the activation
    for i in [2, *E, *R, *T]:
        old.extend(early.ternary((1, -i), N))
    for i in [*E, *R, *T]:
        for j in (1, 2):
            old.extend(early.product_gate(i+j, i, 2, N))
    assert all(any(y < 0 for y in c) for c in old)
    return old, residual


def gate_score():
    # Both copies are charged independently, even for unequal output flips.
    # When the mask moves take an unbiased edge. Otherwise the displaced bit
    # needs no distributional bound, only the unbiased mask.
    worst = {}
    for du, dx in ((1, 0), (1, 1), (0, 1)):
        scores = []
        for shifts in product(range(2), repeat=2):
            scores.append(sum(1 for x, u in product(range(2), repeat=2)
                              for dt in shifts if (x & u) ^ dt != ((x ^ dx) & (u ^ du))))
        if du == 0:
            for u, dt in product(range(2), repeat=2):
                assert all(((x & u) ^ dt != ((x ^ dx) & u)) == (u != dt)
                           for x in range(2))
        worst[du, dx] = min(scores)
    assert set(worst.values()) == {4}
    print("four times minimum shift score", worst, flush=True)


def measurement():
    rng = Random(1871001)
    cols = [rng.getrandbits(25) for _ in range(N+1)]
    for a, b in zip(E, R):
        cols[b:b+3] = cols[a:a+3]
    for j, x in enumerate(T):
        cols[x] = 1 << j
        cols[x+2] = cols[x+1]
    rows = [[sum(((c >> (5*i+j)) & 1) << l for l, c in enumerate(cols))
             for j in range(5)] for i in range(5)]
    return cols, rows


def delta(cols, u):
    """Flip one filler and repair exactly the 25 readings, leaving edges alone."""
    def move(x):
        return (7 if u else 1) << x
    s = move(R[0])
    s |= sum(move(T[i]) for i in support(linear(cols, s)))
    assert not linear(cols, s) and s >> R[0] & 1
    return s >> 1


def origins(cols, u, change):
    # All 25 row sums are prescribed, including the first row of each group.
    base = 1 | (1 << 1) | (u << 2)
    for z in range(32):
        requested = sum(1 << (5*i) for i in support(z))
        repair = linear(cols, base) ^ requested
        w = base | sum((7 if u else 1) << T[i] for i in support(repair))
        w ^= change << 1
        assert linear(cols, w) == requested and fold(requested) == z
        yield w >> 1


def physical_mask(cols, u):
    """Formal edge coefficients for the whole source at this mask value."""
    coeffs = [0] * (PAD+1)
    for i, (a, b) in enumerate(zip(E, R)):
        for j in (a, b):
            coeffs[OFFSET+j] = 1 << i
            coeffs[OFFSET+j+1] = coeffs[OFFSET+j+2] = u << i
    p = OFFSET+N+5
    for i in range(5):
        for j in range(5):
            p += 1
            for l, c in enumerate(cols[1:], 1):
                p += 1
                coeffs[p] = coeffs[p-1] ^ (coeffs[OFFSET+l] if c >> (5*i+j) & 1 else 0)
            assert not coeffs[p]
        p += 5
    assert p <= PAD and max(v.bit_count() for v in coeffs) == 1
    return coeffs


def packed_source(cols, masks, true, u, change):
    # First two columns use the actual old assignment, without formal edges.
    vals = [3 * ((true >> i) & 1) for i in range(PAD)]
    for z, w in enumerate(origins(cols, u, change)):
        _, v, query, _ = source(N, w, [], [], masks, PAD)
        assert query == z
        for j in support(v):
            vals[j] |= PAIRS[z]
    return [0, *vals], physical_mask(cols, u)


def main():
    core = parity_core()
    old, residual = encode(core[2], gram(*core))
    gate_score()
    cols, masks = measurement()
    data = source(N, 0, [], [], masks, PAD)
    data[0].extend(tuple(i+OFFSET if i > 0 else i-OFFSET for i in c) for c in old)
    with patch.object(late, "PAD", PAD):
        f, true = late.circuit(400, source=lambda: data)
    size, clauses = f.full()
    a, b = f.pair(true)
    perm, printed = late.rename(size, clauses, Random(847))
    del clauses
    first, second = (late.relabel(w, perm) for w in (a, b))
    assert first != second and late.satisfied(printed, first, second)
    assert first ^ (first ^ second) == second
    assert delta(cols, 0) != delta(cols, 1)
    print("signed", size, len(printed), "true", data[2], "old", N, len(old),
          "switch", perm[OFFSET+1], "swap", (first ^ second).bit_count(), flush=True)
    for u in range(2):
        diff = delta(cols, u)
        for change in (0, diff):
            vals, names = packed_source(cols, masks, true, u, change)
            symbolic(f, vals, names)
            assert max(t.bit_count() for t in names) == 1
            assert check(printed, perm, vals, names, residual) == len(residual)
            # The physical XOR response is fixed at each u and hence affine in u.
            if not change:
                before = vals
                continue
            assert all((x ^ y) & SYN in (0, SYN) for x, y in zip(before, vals))
            support_delta = sum((x ^ y) & SYN != 0 for x, y in zip(before, vals))
            assert support_delta > 0 and all(before[j] == vals[j] for j in f.tags.values())
            print("mask", u, "proposals", len(PAIRS), "endpoints", 2,
                  "old changes", change.bit_count(), "all changes", support_delta,
                  "residual before and after", len(residual), flush=True)
            del before, vals, names


if __name__ == "__main__":
    main()
