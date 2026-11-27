"""Count-boundary OR restrictions after mixed minimization, and exact nonlinear cost."""

from itertools import combinations

from singer_sat_interfaces import gate
from witness_preserving_pins import raw


def submasks(mask):
    s = mask
    while s:
        yield s
        s = (s-1) & mask
    yield 0


def choose(mask, count):
    bits = [1 << i for i in range(mask.bit_length()) if mask & (1 << i)]
    return (sum(v) for v in combinations(bits, count))


def walsh(values):
    out = list(values)
    stride = 1
    while stride < len(out):
        for start in range(0, len(out), 2*stride):
            for i in range(start, start+stride):
                a, b = out[i], out[i+stride]
                out[i], out[i+stride] = a+b, a-b
        stride *= 2
    return out


def expand(mask, packed):
    positions = [i for i in range(mask.bit_length()) if mask & (1 << i)]
    return sum(((packed >> j) & 1) << i for j, i in enumerate(positions))


def residual_control(n, N, clauses):
    old_loss = [raw(x, clauses) for x in range(1 << n)]
    k = N//2
    joint = [[cost + int(b.bit_count() != k+(x & 1)) for b in range(1 << N)]
             for x, cost in enumerate(old_loss)]
    # This affine section is valid for all old inputs, including failing ones.
    for x, cost in enumerate(old_loss):
        canonical = (1 << k)-1 + ((x & 1) << k)
        assert joint[x][canonical] == min(joint[x]) == cost
    xmask, bmask = (1 << n)-1, (1 << N)-1
    calls = restrictions = coefficients = both_targets = 0
    for total in range(3):
        for gone in combinations(range(n+N), total):
            ox = sum(1 << i for i in gone if i < n)
            bc = sum(1 << (i-n) for i in gone if i >= n)
            exposed_x, exposed_b = xmask ^ ox, bmask ^ bc
            table = {}
            for x, row in enumerate(joint):
                for b, value in enumerate(row):
                    key = (x & exposed_x, b & exposed_b)
                    table[key] = min(value, table.get(key, value))
            calls += 1
            for old in submasks(exposed_x):
                targets = {k+(x & 1) for x in range(1 << n)
                           if x & exposed_x == old and old_loss[x] == 0}
                if not targets:
                    continue
                t = max(targets)
                both_targets += len(targets) == 2
                bits = exposed_b.bit_count()
                count_words = [expand(exposed_b, w) for w in range(1 << bits)]
                spectrum = walsh([table[old, b] for b in count_words])
                nonzero = [b for b, v in zip(count_words, spectrum) if v]
                for r in range(1, min(4, bits-t)+1):
                    for selected in choose(exposed_b, r):
                        # Restriction only implies some surviving global coefficient
                        # contains the selected set; the global coefficient indexed
                        # by precisely these count sites can itself vanish.
                        assert any(a & selected == selected for a in nonzero)
                        points = [expand(selected, z) for z in range(1 << r)]
                        for ones in choose(exposed_b ^ selected, t):
                            values = [table[old, ones | z] for z in points]
                            assert values == [0]+[1]*((1 << r)-1)
                            assert walsh(values) == [(1 << r)-1]+[-1]*((1 << r)-1)
                            restrictions += 1
                            coefficients += (1 << r)-1
    return calls, restrictions, coefficients, both_targets


def proper_gate_count():
    # N=3, k=1. Two half adders give hi,lo and the point is accepted at
    # hi=x0, lo=1-x0. Number wires from x0 and the three count terminals.
    rows = []
    ops = []
    def apply(left, right, operation):
        out = 4+len(ops)
        gate(rows, (left, right, out), lambda a, b, c: operation(a, b) == c)
        ops.append((left, right, operation))
        return out
    xor = lambda x, y: x ^ y
    and_ = lambda x, y: x & y
    s = apply(1, 2, xor)
    carry = apply(1, 2, and_)
    low = apply(s, 3, xor)
    high = apply(carry, apply(s, 3, and_), lambda x, y: x | y)
    good_high = apply(high, 0, lambda x, y: 1 ^ x ^ y)
    good_low = apply(low, 0, xor)
    out = apply(good_high, good_low, and_)
    gate(rows, (out, out+1, out+2), lambda y, a, b: (y, a, b) == (1, 0, 0))
    assert all(len(row) == len(set(map(abs, row))) == 3 for row in rows)
    tested = 0
    for public in range(16):
        theory = int((public >> 1).bit_count() != 1+(public & 1))
        honest = public
        for i, (a, b, op) in enumerate(ops, 4):
            honest |= op((honest >> a) & 1, (honest >> b) & 1) << i
        losses = [raw(public | private << 4, rows) for private in range(1 << (len(ops)+2))]
        assert min(losses) == raw(honest, rows) == theory
        assert losses.count(0) == 1-theory
        tested += len(losses)
    return len(ops), len(rows), tested


if __name__ == "__main__":
    instances = [
        (3, 5, [(1, -2, 3)]),
        (4, 6, [(1, 2, 3), (-1, 2, -4), (-2, 3, 4), (-1, -2, -3)]),
        # Four clauses force x0=0; using N=8 leaves room for four selected sites.
        (3, 8, [(-1, a*2, b*3) for a in (-1, 1) for b in (-1, 1)]),
    ]
    for n, N, rows in instances:
        print("old/count sites; mixed minima, OR restrictions, Fourier checks, mixed targets:",
              (n, N), residual_control(n, N, rows))
    central = walsh([int(b.bit_count() != 3) for b in range(64)])
    assert all(not c for i, c in enumerate(central) if i.bit_count() % 2)
    print("zero unrestricted odd coefficients at central count:", sum(i.bit_count() % 2 for i in range(64)))
    print("proper count gates, clauses and private-extension comparisons:", proper_gate_count())
