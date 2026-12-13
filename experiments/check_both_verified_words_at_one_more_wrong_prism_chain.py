"""Check marked addresses using only the actual numbered rows for scoring."""
from collections import Counter
from fractions import Fraction
from math import ceil, comb, floor
from hashlib import sha256
from itertools import chain, permutations, product
from unittest.mock import patch

import numpy as np

import decode_affine_prism_by_all_incident_lines as wire
from check_field_anchors_on_tied_prism_rows import SmallTable, layout
from deterministic_tensor_lists_for_affine_prism_votes import BinaryLists
from field_anchors_for_incident_prism_lists import FieldAnchors
from majority_on_uniform_reached_regular_syndromes import LinearForms
from near_uniform_protected_syndromes_by_affine_sampling import Field
from verifying_a_public_pair_without_a_supplied_lift import verify_pair


def packet():
    a = wire.AffineDecoder(Field(4), 2, 2, SmallTable())
    f = FieldAnchors(a, BinaryLists(LinearForms(4), 1), list(range(4)), 2, 3)
    m = layout(a.encode(a.outer.words[1, 2]))
    rows = np.fromiter(chain.from_iterable(m.rows()), dtype="<i4").reshape((m.size, 3))
    assert m.size == 3144952 and 8*m.t == m.size
    assert np.all(np.bincount(rows.flat) == 3)
    assert np.all(np.diff(np.sort(rows, axis=1), axis=1) > 0)
    assert sha256(rows).hexdigest() == "22655cf1c38edadffc222836f09606c8168b104f800b3b2cec94697ab56e352b"
    print("raw", m.size, m.t, m.fixed, m.c.size, m.k, m.c.rep,
          m.c.aux, len(m.triples), m.marker, sha256(rows).hexdigest())
    return a, f, m, rows


def dense_word(m, X):
    return np.frombuffer(m.lift(int.from_bytes(np.packbits(X, bitorder="little"), "little")), dtype=np.uint8)


def image(rows, x):
    bits = np.frombuffer(x, dtype=np.uint8)
    assert np.max(bits) <= 1 and len(bits) == len(rows)
    return bits[rows].sum(axis=1, dtype=np.uint8) % 2


def half(m, S):
    x = np.zeros(m.size, dtype=np.uint8)
    for i, triple in enumerate(m.triples):
        chunk = x[m.fixed+3*m.k*i:m.fixed+3*m.k*(i+1)].reshape(m.k, 3)
        chunk[:m.k//2, :] = [int(j in S) for j in triple]
    return x


def checked_pair(m, f, rows, sigma, s):
    native = wire.syndrome
    history = []

    def observed(model, x):
        value = native(model, x)
        test = image(rows, x)
        assert bytearray(test) == value
        history.append((bytes(test), bytes(x)))
        return value

    with patch.object(wire, 'syndrome', observed):
        ok, l, r = verify_pair(m, f, bytearray(sigma), bytearray(s))
    costs = []
    for addr, (bit, status, attempts) in zip((s, s ^ sigma), (l, r)):
        assert 0 <= attempts <= m.k+3
        if status == "verified":
            # Read the last admissible physical check on this address.
            x = next(x for tgt, x in reversed(history) if tgt == bytes(
                addr) and sum(x) <= m.t and x[m.marker] == bit)
            assert np.array_equal(image(rows, x), addr)
            costs.append(sum(x))
    assert ok == (len(costs) == 2)
    print("attempt", ok, l, r, costs, len(history))
    return ok, l, r, costs


def original():
    a, f, m, rows = packet()
    den = a.encode(a.outer.words[1, 2])
    z = dense_word(m, den)
    assert not image(rows, z).any() and z[m.marker] == 1 and z.sum() > 2*m.t
    for b in (0, 1):
        spike = tuple(int(j == 1-b) for j in range(16))
        assert spike not in a.outer.words.values()
        X = a.encode(spike)
        d = dense_word(m, X)
        S = {i for i, v in enumerate(X) if v}
        x = half(m, S)
        delta, s = image(rows, d), image(rows, x)
        assert np.array_equal(image(rows, x ^ d), s ^ delta)
        ok, l, r, costs = checked_pair(m, f, rows, delta, s)
        assert ok and l[0] ^ r[0] == b and costs == [55296, 62640+2*b]
    d = dense_word(m, a.encode(a.outer.words[2, 3]))
    raw_components(m, rows, z, d)
    delta = image(rows, d)
    zero = np.zeros(m.size, dtype=np.uint8)
    ok, l, r, costs = checked_pair(m, f, rows, delta, zero)
    assert not ok and costs == [0] and l == (0, "verified", 1) and r == (0, "decline", 3)

    physical_boundary(a, f, m, rows, z)


def raw_components(m, rows, null, heavy):
    """For these sparse instances, equality components replace elimination."""
    face = 2*m.c.unpadded
    short = len(m.triples)
    a = m.finish-(3*m.k-2)*short
    b = a-4*m.groups
    # Each group has taps h0,h1,h2 satisfying hi = u+v and h0+h1+h2=0.
    block = rows[b:a].reshape(-1, 4, 3)
    taps = np.arange(face, m.fixed, 5)
    assert np.array_equal(block, taps[:, None, None]+np.array(
        [[0, 3, 4], [1, 3, 4], [2, 3, 4], [0, 1, 2]]))

    # A chain row at level j and the next two rows imply equality
    # across levels j,j+1 in lanes 0,1. Vertical parity forces lane 2.
    tail = rows[a:m.finish].reshape(short, 3*m.k-2, 3)
    slices = np.arange(m.fixed, m.finish).reshape(short, m.k, 3)
    assert np.array_equal(tail[:, ::3], slices)
    for j in (0, 1):
        mask = np.eye(3, dtype=int)[j]*3
        assert np.array_equal(tail[:, 1+j::3], slices[:, :-1]+mask)

    # Map tap columns to one forced-zero vertex. All other prefix rows
    # assert unary zeros or pair equalities on these actual labels.
    links = [[] for _ in range(face+3*short+1)]
    zero = len(links)-1

    def collapse(i):
        if i < face:
            return i
        if i < m.fixed:
            assert (i-face) % 5 < 3
            return zero
        assert i < m.finish
        block, lane = divmod(i-m.fixed, 3*m.k)
        return face+3*block+lane % 3

    for row in rows[:b].tolist():
        x, y, z = sorted(collapse(i) for i in row)
        assert z == zero
        links[x].append(y)
        links[y].append(x)
    seen = set()
    counts = []
    reduced = np.concatenate(
        (null[:face], null[m.fixed:m.finish].reshape(short, m.k, 3)[:, 0, :].ravel(), [0]))
    for seed in (zero, m.marker):
        assert seed not in seen
        todo = [seed]
        before = len(seen)
        while todo:
            x = todo.pop()
            if x not in seen:
                seen.add(x)
                assert reduced[x] == (seed != zero)
                todo.extend(links[x])
        counts.append(len(seen)-before)
    assert sum(counts) == len(links)
    mandatory = np.r_[0:face, m.fixed:m.finish]
    assert int(null[mandatory].sum()) == int(null.sum()) == 2*m.t+4
    assert int(heavy[mandatory].sum()) == int(heavy.sum()) == 2*m.t+2
    costs = [int((heavy ^ d)[mandatory].sum()) for d in (0, null)]
    assert sorted(costs) == [2*m.t+2, 2*m.t+4]
    print("two forced components", counts, "core plus chains", costs)


def physical_boundary(a, f, m, rows, z):
    ids = {i for t in m.triples for i in t}
    T = {j for j, t in enumerate(a.encode(a.outer.words[1, 2])) if t}
    for b in (0, 1):
        W = a.encode(tuple(int(t == 1-b) for t in range(16)))
        d = dense_word(m, W)
        S = {j for j, t in enumerate(W) if t}
        added = sorted(ids-(S | T))
        assert len(added) == 1496
        assert not d[2*m.c.unpadded:m.fixed].any() and not d[m.finish:].any()
        aux = int(d[:m.fixed].sum())
        assert aux == 7344+2*b
        last = 2*(m.t-aux)//m.k-len(S)
        assert last == 1290
        for error in (last, last+1):
            for miss in (0, len(S)):
                g = (S if miss == 0 else set()) | set(added[:error-miss])
                assert len(S ^ g) == error
                x = half(m, g)
                y = x ^ d
                assert x.sum() == m.k//2*len(g) <= m.t
                assert y.sum() == aux+(len(S)+error)*m.k//2
                assert (y ^ z).sum() > y.sum()
                assert bool(y.sum() <= m.t) == (error == last)
                assert np.array_equal(image(rows, x) ^ image(rows, y), image(rows, d))
                print('literal threshold', b, error, miss, int(
                    x.sum()), int(y.sum()), int((y ^ z).sum()))
                if b and not miss:
                    ok, l, r, costs = checked_pair(m, f, rows, image(rows, d), image(rows, x))
                    assert ok == (error == last)
                    assert l == (0, "verified", 1)
                    if ok:
                        assert r == (1, "verified", 1) and costs == [385536, 392882]
                    else:
                        assert r == (0, "decline", 3) and costs == [385792]


def linear_events():
    # A nonzero field-valued evaluation at the third slot couples two
    # independent form blocks. Test the actual form arithmetic on one axis.
    small = Field(4)
    histogram = Counter()
    for i, j, k in permutations(range(4), 3):
        for A, B, C in product(range(4), repeat=3):
            hits = 0
            for u, v in product(range(4), repeat=2):
                hits += all(((u ^ small.mul(t, v)) & f).bit_count() &
                            1 for t, f in zip((i, j, k), (A, B, C)))
            assert hits in (0, 2)
            histogram[hits] += 1
    print("order four triple counts", histogram)

    Q = 65536
    F = Field(Q)
    mask = Q-1
    cases = Counter()
    # A slot with coefficient P(x) uses h dot P(x). In binary
    # coordinates of (start,direction) its functional is this 32-bit mask.

    def row(t, A):
        return A | sum((((F.mul(t, 1 << i) & A).bit_count() & 1) << (i+16)) for i in range(16))

    for i, j, k in permutations((0, 1, 2, 41, 648), 3):
        for A, B, C in product((0, 1, 2, 15, mask), repeat=3):
            a, b, c = row(i, A), row(j, B), row(k, C)
            if not (a and b and c):
                cases["root"] += 1
                continue
            assert len({a, b, c}) == 3
            cases["inconsistent" if a ^ b == c else "rank three"] += 1
            for u, v in ((0, 0), (mask, 0), (131, 72), (57, 2)):
                for t, r, f in zip((i, j, k), (a, b, c), (A, B, C)):
                    assert (r & (u | (v << 16))).bit_count() % 2 == (
                        (u ^ F.mul(t, v)) & f).bit_count() % 2
    # Force the dependent case in the actual field. The bit mask obtained
    # by precomposing a dot product with doubling is another dot product.
    A = (row(2, 1) >> 16) ^ 1
    B = A ^ 1
    assert A and B and (row(0, A) ^ row(1, B)) == row(2, 1)
    assert histogram == {0: 960, 2: 576}
    print("actual field form cases", F.modulus, cases)


def cutoffs():
    F = Fraction
    m = 649
    p = F(1, 2**19)
    eta = m*p/2
    delta = F(31, 32)*2*F(27, 64)*F(63, 128)**18
    tau = F("0.053667618054")
    assert tau**2 > 2*(m-1)*delta*(1-tau)
    LL = (1-tau)*m*delta/2
    H = m*p-comb(m, 2)*p**2+comb(m, 3)*p**3
    assert (m-1)*p < 1 and 0 < p < H < 2*eta
    assert LL*(m-1) > (H-p)/2
    for Q in (65536, 4*65536, 4**30):
        B = Q**80
        price = LL*(1-F(m-1, Q))
        weight = (H*(Q-1)+p)/(2*Q)
        assert weight < eta and price >= F("0.0007140338454")
        assert price > weight+F("0.00009549097")
        assert price > eta+F("0.000095")
        if Q == 65536:
            assert price < weight+F("0.00009549098")
            assert price < eta+F("0.00009510")
        # Largest integral total cost below the stated strict threshold.
        last = ceil(B*price)-1
        for nominal in (weight, eta):
            size = floor(B*nominal)
            upper = last-size
            assert 0 < upper < size
            for errors in (upper, upper+1):
                for miss in (0, errors//2, errors):
                    extra = errors-miss
                    first = size-miss+extra
                    second = first+2*miss
                    assert first <= second == size+errors
                    assert (second < B*price) == (errors == upper)
                    assert B**2*second//2+3000*B**2 < B**3//8
        print("radius", Q, *map(float, (eta, weight, price, price-weight)))


if __name__ == "__main__":
    linear_events()
    cutoffs()
    original()
