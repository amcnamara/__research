"""Iterate the one-sided polynomial test on actual shared-eliminator rows.

A row is removed precisely when some F2 linear combination of the
current features vanishes everywhere on the opposite side but not here.
The code eliminates a whole round at once. A basis of each kernel spells
out an equivalent ordered list of nonzero detectors.
"""

import cutting_a_false_acceptance_without_copying_the_shared_circuit as old


def insert(D, bits, zone):
    while k := bits & zone:
        p = k.bit_length() - 1
        if p not in D:
            D[p] = bits
            return 0
        bits ^= D[p]
    return bits


def reduce_features(bits, zone):
    D = {}
    for v in bits:
        insert(D, v & zone, zone)
    return list(D.values())


def detected(features, zone):
    D = {}
    bad = 0
    for v in features:
        bad |= insert(D, v, zone)
    return bad, len(D)


def monomials(names, d, U):
    span = [U]
    for _ in range(d):
        span = reduce_features((a & b for a in span for b in names), U)
    return span


def peel(names, d, X, Y):
    log = []
    while True:
        Z = X | Y
        W = monomials(names, d, Z)
        ys, r = detected(W, X)
        xs, s = detected(W, Y)
        assert not (ys & X or xs & Y)
        log.append((X.bit_count(), Y.bit_count(), len(W), r, s))
        if not (xs | ys):
            return X, Y, log
        X ^= xs
        Y ^= ys
        if not X or not Y:
            return 0, 0, log


def read():
    names, layout, _, inputs, tags = old.check_layout()
    U = (1 << 1024) - 1
    X = old.pattern(old.leaf(j) for j in range(1024))
    Y = U ^ X
    assert X.bit_count() == 362 and Y.bit_count() == 662
    assert old.literal_oracle(names, layout, inputs) == 0xCCCC
    return names, layout, inputs, tags, X, Y


def compare():
    names, layout, inputs, _tags, X, Y = read()
    U = X | Y
    base = reduce_features([U] + inputs, U)
    for d in range(1, 4):
        A, B, log = peel(base, d, X, Y)
        assert (A | B).bit_count() == {1: 1024, 2: 576, 3: 0}[d]
        print("alone", d, log, flush=True)
    for restore in [False, True]:
        d, _, [(choice, _)] = old.compile_packet_solver(
            names, layout, [0], restore=restore
        )
        V = d.evaluate(inputs, (1 << 1040) - 1)
        G = old.Graph(d, choice)
        assert V[choice] & U == X
        for order in (1, 2, 3):
            A, B, _lg = peel(base, order, X, Y)
            log = []
            keep = base.copy()
            basis = {v.bit_length() - 1: v for v in keep}
            if A:
                for i, g in enumerate(G.rows):
                    before = A | B
                    insert(basis, V[g] & before, before)
                    if len(basis) == len(keep):
                        continue
                    keep = list(basis.values())
                    A, B, L = peel(keep, order, A, B)
                    log.append((i, g, len(keep), L[0][2], A.bit_count(), B.bit_count()))
                    if not A:
                        break
                    if before != (A | B):
                        keep = reduce_features(keep, A | B)
                        basis = {v.bit_length() - 1: v for v in keep}
            assert not A and not B and len(log) == {1: 72, 2: 4, 3: 0}[order]
            print(
                "old",
                restore,
                order,
                len(G.rows),
                len(log),
                log[:3],
                log[-2:],
                flush=True,
            )


def transcript(records, terms):
    # Same list, replayed one detector at a time on the ten genuine
    # input columns. Constant one appears as a factor.
    X, Y = records
    names = [X | Y] + [terms[1 << i] for i in range(10)]
    names.extend([terms[1] & terms[b] for b in [40, 18]])
    raw = [x & y for j, x in enumerate(names) for y in names[: j + 1]]
    tests = []
    A, B = X, Y
    while A and B:
        smaller = []
        for label, zone in [(1, B), (0, A)]:
            pivots = {}
            remove = 0
            for i, t in enumerate(raw):
                code = 1 << i
                while k := (t & zone).bit_length():
                    if k not in pivots:
                        pivots[k] = t, code
                        break
                    row, prev = pivots[k]
                    t ^= row
                    code ^= prev
                else:
                    if t & (A | B) & ~remove:
                        tests.append((code, label))
                        remove |= t
            smaller.append(remove)
        assert any(smaller)
        A &= ~smaller[0]
        B &= ~smaller[1]
    output = int(bool(A))
    for i in range(1024):
        w = [1] + [(i >> k) & 1 for k in range(10)]
        w += [w[1] & (w[4] ^ w[6]), w[1] & (w[2] ^ w[5])]
        features = sum(
            (s & t) << (j * (j + 1) // 2 + k)
            for j, s in enumerate(w)
            for k, t in enumerate(w[: j + 1])
        )
        out = next(
            (label for code, label in tests if (code & features).bit_count() % 2),
            output,
        )
        assert out == old.leaf(i)
    sign = [int(old.leaf(i)) for i in range(1024)]
    for j in range(10):
        for i in range(1024):
            if i >> j & 1:
                sign[i] ^= sign[i ^ (1 << j)]
    assert max(i.bit_count() for i, b in enumerate(sign) if b) == 9
    print(
        "replayed exact ordered list",
        len(tests),
        output,
        "raw output degree",
        9,
        flush=True,
    )


def one_product(rows, base):
    X, Y = rows
    terms = [0]
    for v in base[1:]:
        terms.extend(v ^ b for b in terms[:])
    assert len(terms) == 1024 and base[0] == X | Y
    A, B, _ = peel(base, 2, X, Y)
    names = reduce_features(base, A | B)
    assert len(names) == 11
    hits = 0
    best = (1025, None)
    hist = {}
    for a in range(1, 1024):
        for b in range(a + 1, 1024):
            if b > a ^ b:
                continue
            hits += 1
            C, D, _ = peel(names + [terms[a] & terms[b]], 2, A, B)
            n = (C | D).bit_count()
            hist[n] = hist.get(n, 0) + 1
            if n < best[0]:
                best = (n, (a, b))
                print("one", hits, best, flush=True)
                assert n > 0
    assert hits == 174251 and best == (304, (1, 40)) and hist[304] == 2
    transcript(rows, terms)
    for t in [terms[1], (X | Y) ^ terms[1]]:
        J, K, log = peel(base, 2, X & t, Y & t)
        assert not (J | K)
        print("fixed control", log, flush=True)
    print("all", hits, best, len(hist), sorted(hist.items())[:12], flush=True)


def products():
    _, _, inputs, _, X, Y = read()
    cols = {i & (X | Y) for i in inputs}
    base = [X | Y] + [old.pattern((j >> k) & 1 for j in range(1024)) for k in range(10)]
    assert set(base[1:]) <= cols <= set(base) | {0}
    one_product((X, Y), base)


if __name__ == "__main__":
    products()
    compare()
