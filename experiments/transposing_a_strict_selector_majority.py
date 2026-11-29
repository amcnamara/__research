"""Two isomorphic selector states and their actual native work on a trailing-cover cycle."""

from fractions import Fraction as Q
from itertools import product
from math import prod

from native_loss_after_pin_reversal import trailing_rows
from sampler_cut_mixtures import mgg_edges


MASK = (6, 6, 7, 7, 7, 7)


def selector(row, column, transposed=False):
    if transposed:
        row, column = column, row
    return (MASK[row % 6] >> (column % 3)) & 1


def selector_word(side, transposed=False):
    if side < 12 or side % 12:
        raise ValueError("use a selector side divisible by twelve")
    return tuple(selector(i, j, transposed) for i, j in product(range(side), repeat=2))


def core(ports, word, degree):
    keep = {i for i, bit in enumerate(word) if bit}
    counts = {i: sum(v in keep for v in ports[i]) for i in keep}
    pending = [i for i in keep if counts[i] < degree]
    while pending:
        i = pending.pop()
        if i not in keep:
            continue
        keep.remove(i)
        for v in ports[i]:
            if v in keep:
                counts[v] -= 1
                if counts[v] < degree:
                    pending.append(v)
    return keep


def check_graphs():
    checks = 0
    for side in (12, 24, 36, 48, 72):
        n = side**2
        ports = [[] for _ in range(n)]
        edges = mgg_edges(side)
        for i, j in edges:
            ports[i].append(j)
            ports[j].append(i)
        x, y = (selector_word(side, t) for t in (False, True))
        def swap(v):
            return v % side*side + v//side
        for i, ns in enumerate(ports):
            assert sorted(swap(v) for v in ns) == sorted(ports[swap(i)])
            assert x[i] == y[swap(i)]
            for word in (x, y):
                assert 8-len(ns)+sum(word[v] == word[i] for v in ns) >= 5
                assert word[i] == word[(i+n//2) % n]
            checks += 1
        for word in (x, y):
            assert sum(word) == 8*n//9
            assert sum(word[i] != word[j] for i, j in edges) == n//3
        for d in (3, 4, 5):
            assert {swap(v) for v in core(ports, x, d)} == core(ports, y, d)
        assert len(core(ports, x, 3)) >= 2*n//3-2*side
    return checks


def gate_loss(t, literal, trailing, gate):
    """Read all four actual guarded rows and the actual final OR at the indicated gate."""
    guards = sum((t, 1-literal, gate) == (s, value, 1-(s & value))
                 for s, value in product(range(2), repeat=2))
    return guards + int(gate and not any(trailing))


def check_active_failures():
    checks = 0
    length = 12
    rows = trailing_rows(length)
    for row_type in (0, 2):
        active = [selector(row_type, j) for j in range(length)]
        for raw in product(range(2), repeat=length):
            pins = sum(b and not t for b, t in zip(raw, active))
            losses = [min(gate_loss(t, raw[first], (raw[b], raw[c]), g) for g in range(2))
                      for t, (first, b, c) in zip(active, rows)]
            native = sum(not any(raw[i] for i in row) for row in rows)
            assert native <= 2*sum(losses)+pins
            checks += 1
    return checks


def reduced_block(exterior, block, lam):
    """Sum all actual gates on the eight clauses touching x[-1],...,x[4] at a 001111 block."""
    raw = dict(zip((-3, -2, 5, 6), exterior))
    raw.update(zip(range(-1, 5), block))
    zero_cost = int(not (raw[0] or raw[1]))
    mass = lam**(raw[0]+raw[1])
    for j in range(-3, 5):
        scope = (j, j+1, j+2)
        first = next(i for i in scope if i % 3)
        tails = tuple(raw[i] for i in scope if i != first)
        active = int(j % 6 >= 2)
        losses = [gate_loss(active, raw[first], tails, g) for g in range(2)]
        mass *= sum(lam**d for d in losses)
        zero_cost &= min(losses) == 0
    return mass, zero_cost, int(not (raw[0] or raw[1] or raw[2]))


def check_local_masses():
    checked = 0
    ground_ratios = set()
    for ext in product(range(2), repeat=4):
        for lam in (Q(1, 1024), Q(1, 2**48)):
            table = [reduced_block(ext, block, lam) for block in product(range(2), repeat=6)]
            good = [(m, f) for m, z, f in table if z]
            ground_ratios.add(Q(sum(f for _, f in good), len(good)))
            assert sum(m*f for m, _, f in table)/sum(m for m, _, _ in table) > Q(2, 5)
            checked += len(table)
    assert ground_ratios == {Q(3, 7), Q(1, 2)}
    return checked, sorted(ground_ratios)


def check_stopped_mass():
    """Use integer powers for the asymptotic rate bound, and exact flows on a complete fixture."""
    bridge = Q(101, 100)**2
    factor = Q(3, 5)+Q(2, 5*128)
    # Exponents 2, 19, 7000 and 200 per n are cleared by 133000.
    assert bridge**133000 * factor**7000 * 128**19 * 2**665 < 1
    states = tuple(product(range(2), repeat=5))
    weights = [prod(1+(i+2)*b for i, b in enumerate(x))*(1+3*(x[0] == x[3])) for x in states]
    checks = 0
    for h in product(range(2), repeat=2):
        z = sum(w for x, w in zip(states, weights) if x[:2] == h)
        p = [Q(w, z) if x[:2] == h else Q(0) for x, w in zip(states, weights)]
        for time in range(13):
            assert all(m <= Q(w, z) for m, w in zip(p, weights))
            checks += len(p)
            new = [Q(0)]*len(p)
            for i, m in enumerate(p):
                j = i ^ (1 << ((2*time+1) % 5))
                take = Q(weights[j], weights[j]+weights[i])
                new[j] += m*take
                new[i] += m*(1-take)
            p = new
    return checks


if __name__ == '__main__':
    print("Literal selector neighborhoods and core transpositions", check_graphs(), flush=True)
    print("Native loss comparisons", check_active_failures(), flush=True)
    print("Gate-summed six-site assignments and conditional ground probabilities", check_local_masses(), flush=True)
    print("Unforced invariant-law coordinates and certified Chernoff exponent", check_stopped_mass(), flush=True)
