"""Reduce the test degree by one using a common random translate.

Use the same four cubic windows, physical signs and address columns as
one_more_sign_in_a_counted_window.py. --full rechecks both signed pairs.
"""
from array import array
from fractions import Fraction as F
from random import Random
from sys import argv
from unittest.mock import patch

from one_more_sign_in_a_counted_window import Windows, base, X, N, P, parity


def no_ones(p, r):
    a = [1 << j for j in range(r)] + [(1 << r) - 1]
    for j in range(r+1, p+1):
        # A first run ending here has a clean prefix, zero, then r ones.
        a.append(2*a[-1] - a[j-r-1])
    return a[p]


def residual(v):
    return sum(((v >> i & 7) == 7) << i for i in range(P-2))


def derivative(v, s):
    # Nonempty choices from the translate, each with at most two x bits.
    def component(i):
        a, b = (v >> i) & 7, (s >> i) & 7
        return sum((a & (7 ^ u) == (7 ^ u)) and (b & u == u)
                   for u in range(1, 8)) % 2
    return sum(component(i) << i for i in range(P-2))


def instance():
    layout = Windows(0)
    rng = Random(1928)
    for _ in range(100):
        raw = [rng.getrandbits(25) for _ in range(layout.n+1)]
        columns = list(map(base.physical.fold, raw))
        if all(columns[j] & 1 for j in layout.window):
            break
    else:
        raise AssertionError
    high = [columns[j] for j in layout.window]
    constant = base.dot(columns, 1 + 2*layout.inverse(0))
    prediction = []
    labels = []
    for x in X:
        low = constant
        for i, j in enumerate(layout.switched):
            if x >> i & 1:
                low ^= columns[j]
        for i, j, w in layout.final:
            if (x >> i & 1) and (x >> j & 1):
                low ^= columns[w]
        row = [low ^ base.dot(high, derivative(x, s)) for s in X]
        # The actual setting is solved for the verifier only.
        true = base.dot(columns, 1 + 2*Windows(x).inverse(0))
        assert all((row[s] ^ true) == base.dot(high, residual(x ^ s)) for s in X)
        prediction.append(row)
        labels.append(true)
    return raw, labels, prediction


def kernel():
    # Use a uniform byte, toggling one supported bit only when necessary.
    assert all(base.CHANGES)
    assert len(set(base.CHANGES)) == 8
    result = []
    for b in base.CHANGES:
        masks = [v if parity(v & b) else v ^ (b & -b) for v in range(256)]
        row = [sum(parity(v & d) for v in masks) for d in base.CHANGES]
        assert row == [256 if b == d else 128 for d in base.CHANGES]
        result.append(row)
    return result


def compare(labels, pred):
    for r in range(2, 11):
        for p in range(r, 151):
            count = no_ones(p, r)
            if p <= 12:
                mask = (1 << r)-1
                assert count == sum(all((x >> i & mask) != mask for i in range(p-r+1))
                                    for x in range(1 << p))
            assert (1-F(1, 2**r))**(p-r+1) <= F(count, 1 << p)
            assert F(count, 1 << p) <= (1-F(1, 2**(r+1)))**(p-r)
    k = kernel()
    rho = F(no_ones(P, 3), N)
    results = set()
    for x in X:
        # Average one unrestricted row's four high coefficients independently
        # of the selected physical coefficients used for the other comparison.
        signs = [(-1)**parity(a & residual(x ^ s)) for a in range(16) for s in X]
        assert F(sum(signs), 16*N) == rho
        real = F(sum(k[z & 7][labels[x] & 7] for z in pred[x]), 256*N)
        fake = F(sum(sum(k[z & 7]) for z in pred[x]), 256*N*8)
        assert 2*real - 1 >= rho
        results.add((real, fake, real-fake))
    assert sum((-1)**parity(a & residual(N-1)) for a in range(16)) == 0
    print("clean fraction, settings, predictions, true / fresh / signed", rho, N, N*N, results)


def physical(raw, labels, pred):
    engine = base.physical
    late = engine.late
    k = kernel()
    earlier = None
    for x in (43, 42):
        p = Windows(x)
        word = p.inverse(0)
        val = [0]+[3*base.bit(word, i) for i in range(1, p.n+1)]

        def encode(seed, paired):
            return (), raw, val, [0]*len(val), p.rows

        with patch.object(engine, "encoding", encode), patch.object(engine, "PAIRS", ()), \
             patch.object(engine, "PAD", 4096):
            _, _, data, _ = engine.make(1878, False)
        with patch.object(late, "PAD", 4096):
            f, start = late.circuit(400, source=lambda: data)
        n, clauses = f.full()
        names, rows = base.rename(n, clauses, Random(1878))
        a, b = (base.relabel(v, names) for v in f.pair(start))
        assert a != b and base.satisfied(rows, a, b)
        assert data[2] == labels[x]
        changed = [late.chord(f.direct(f.raw(late.X[i % 8] | ((i >> 3) << 6)), positions=True))
                   for i in range(32)]
        assert changed == base.CHANGES*4
        # Read all eight signed transports and test every output mask.
        active = sum((((a ^ b) >> (abs(names[f.tags[i, i]])-1)) & 1) << i for i in range(8))
        assert active == changed[labels[x]]
        actual = []
        for z in pred[x]:
            d = changed[z]
            reply = [v if parity(v & d) else v ^ (d & -d) for v in range(256)]
            actual.append(sum(parity(v & active) for v in reply))
        assert actual == [k[z & 7][labels[x] & 7] for z in pred[x]]
        print("printed names, clauses, setting, address, separation", n, len(rows), x,
              data[2], F(sum(actual), N*256))
        stream = array("i", (v for row in rows for v in row))
        if earlier is not None:
            assert len(earlier) == len(stream)
            delta = [(i, v, w) for i, (v, w) in enumerate(zip(earlier, stream)) if v != w]
            assert len(delta) == 1 and delta[0][1] == -delta[0][2]
            print("one switch", delta)
        earlier = stream
        del clauses, rows, names, f


if __name__ == "__main__":
    raw, labels, pred = instance()
    compare(labels, pred)
    if "--full" in argv:
        physical(raw, labels, pred)
