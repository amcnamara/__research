"""A fixed matching for all proper ternary clause masks. On a subcube with
a prescribed source answer, the history reader must compute a parity
answer too. Only the ordinary mask is variable, including in that test.
"""

from itertools import pairwise, product
from random import Random

from checking_each_bit_used_to_keep_one_pair_answer import classes, oracle, separated
from checking_the_two_inspections_at_each_live_step import sums
from choosing_a_pair_without_finding_a_propagation_witness import parity
from choosing_one_pair_after_reading_one_history_bit import (
    disjunctions,
    inspect,
    sweep,
    write,
)
from choosing_one_pair_on_a_fixed_matching_of_positive_triples import (
    avoid,
    clause,
    holds,
    matching,
)
from comparing_two_encodings_of_the_same_safe_choices import fixed, packed
from computing_a_safe_pair_by_ordering_two_earlier_links import Tape
from forcing_every_full_pair_to_read_distant_signs import (
    RULER,
    design,
    distance,
    inverse,
)
from keeping_the_same_signed_matching_through_the_last_pair_reply import Setup, template
from ordering_links_when_the_first_true_word_is_already_unique import locked


def hinge(a, b, c, p, on):
    return [(a, b, p if on else -p), (a, c, -p), (-a, -p, -p), (-b, -p, -p)]


def public(n):
    assert n >= 10
    m = 1 << (max(n, 32) - 1).bit_length()
    A = [sum(1 << ((i + a) % m) for a in RULER) for i in range(m)]
    F = template(n)
    slots = [i for i, e in enumerate(F) if max(e) < 0]
    assert len(slots) > 3 * m
    return n, F, slots[: 3 * m], design(A), inverse(A)


def subcube(data, r):
    _, F, slots, _, _ = data
    base = sum(1 << j for j, e in enumerate(F) if min(e) < 0)
    for i, j in enumerate(slots):
        if not (r >> i) & 1:
            base ^= 1 << j
    return base


def prepare(data, mask):
    n, F, slots, G, _ = data
    count = len(G.forms) - 1
    root = count + len(G.markers)
    q = root + n + len(F)
    rows = []
    for gate in G.gates:
        rows.extend(parity(gate, 0))
    for i, (w, u, v, a, b, t) in enumerate(G.markers, 1):
        z = count + i
        rows.extend(parity([w, root + 1 + t % n, z], 0))
        r = (mask >> slots[t]) & 1
        rows.append((u * (1 - 2 * a), v * (1 - 2 * b), z * (2 * (r ^ a ^ b) - 1)))
    start = 6 * q + 3 * len(rows)
    taps = []

    def shifted(a):
        return (root + abs(a)) * (1 if a > 0 else -1)

    for j, e in enumerate(F):
        a, b, c = map(shifted, e)
        rows.extend(hinge(a, b, c, root + n + 1 + j, (mask >> j) & 1))
        taps.append(start + 12 * j + 3)
    P = {w: [] for w in range(1, q + 1)}
    s = 6 * q
    for row in rows:
        for x in row:
            s += 1
            P[abs(x)].append(s if x > 0 else -s)
    J = []
    for i, path in P.items():
        a = 6 * i - 5
        P[i] = [a, a + 3, a + 4, *path, -a - 1, -a - 2, -a - 5]
        J.extend(avoid(x, -y) for x, y in pairwise(P[i]))
    return Setup(s, q, tuple(J), P, {}, tuple(taps))


def lift(data, mask, values):
    n, F, slots, G, B = data
    val = lambda a: values[abs(a) - 1] ^ (a < 0)
    r = sum((((mask >> j) & 1) ^ values[i % n]) << i for i, j in enumerate(slots))
    X = oracle(G.A, B, G, r)
    return (
        X
        + [X[w - 1] ^ values[t % n] for w, _, _, _, _, t in G.markers]
        + list(values)
        + [
            ((mask >> j) & 1) & (1 - val(a)) & (1 - val(b))
            for j, (a, b, c) in enumerate(F)
        ]
    )


def easy(data):
    n, F, _, G, B = data
    # Zero primary solution on this subcube only. No right sides in plan.
    C = sums(len(G.A), B, G)
    zero = C.use(-1, -1, 0)
    for i, (w, *_) in enumerate(G.markers, len(G.forms)):
        C.outputs[i] = C.outputs[w]
    root = len(C.outputs)
    for i in range(n + len(F)):
        C.outputs[root + 1 + i] = zero
    one = C.use(-1, -1, 15)
    for j, (a, b, c) in enumerate(F):
        if a > 0 and b > 0 and c < 0:
            C.outputs[root + n + 1 + j] = one
    return C


def compare(data):
    n, _, slots, G, B = data
    d = distance(B)
    P = classes(G, B)
    answer = separated(P, 3)
    print(
        "labels",
        n,
        len(G.A),
        len(G.gates),
        len(G.markers),
        len(P),
        d,
        answer,
        flush=True,
    )
    C = easy(data)
    D = disjunctions(C)
    S, E = locked(prepare(data, subcube(data, 0)), len(D.gates))
    taps = [S.switched[i] for i in slots]
    rows, refs, pos = write(S, E, taps, D)
    flat, ref = fixed(S, E, taps, C)
    print("layout", S.n, S.H, len(S.J), len(E), len(C.gates), len(D.gates), flush=True)
    for r in (0, 2 ** len(slots) - 1, Random(3434).getrandbits(len(slots))):
        mask = subcube(data, r)
        Z, V = locked(prepare(data, mask), len(D.gates))
        assert E == V
        diff = 0
        for a, b in zip(S.J, Z.J, strict=True):
            assert a[:2] == b[:2]
            diff += (a[2] ^ b[2]) + (a[3] ^ b[3])
        assert diff == 18 * r.bit_count()
        w = lift(data, mask, [0] * n)
        y = Z.inject(w)
        assert holds(y, matching(Z.H))
        W = Tape(Z.H, Z.J)
        alt = list(Z.J)
        k = (S.H - 1).bit_length()

        def read(p, alt=alt, k=k):
            j, t = divmod(abs(p) - 1, 2 * k + 2)
            return ((packed(alt[j], k) >> t) & 1) ^ (p < 0)

        for a, (b, c, F) in zip(rows, flat, strict=True):
            W.add(inspect(W, a))
            alt.append(F[2 * read(b) + read(c)])
        assert W.reads == len(E) and W.pos[-1] == pos
        assert sorted(alt[len(Z.J) :]) == sorted(E) == sorted(W.J[len(Z.J) :])
        assert holds(y, (clause(*a) for a in W.J))
        assert w == [W.read(refs[i]) for i in S.paths] == [read(j) for j in ref]
        signs = [refs[i] for i in S.paths]
        for i in range(Z.n - 1):
            for j in {i + 1, Z.n - 1}:
                edge = inspect(W, sweep(signs, i, j))
                assert y[edge[0]] == 1
        print("signed", diff, sum(w), pos, flush=True)


def controls(data):
    n, F, slots, _, _ = data
    for bits in product(range(2), repeat=4):
        a, b, c, on = bits
        actual = [p for p in [0, 1] if holds(bits[:3] + (p,), hinge(1, 2, 3, 4, on))]
        assert actual == ([on * (1 - a) * (1 - b)] if not on or (a or b or c) else [])
    for r in (0, 2 ** len(slots) - 1, Random(3434).getrandbits(len(slots))):
        mask = subcube(data, r)
        U = [e for j, e in enumerate(F) if mask >> j & 1]
        assert [v for v in product(range(2), repeat=n) if holds(v, U)] == [(0,) * n]
    for x in ([1] * n, [i % 2 for i in range(n)]):
        mask = sum(1 << i for i, e in enumerate(F) if holds(x, [e]))
        S = prepare(data, mask)
        y = S.inject(lift(data, mask, x))
        assert holds(y, matching(S.H)) and holds(y, (clause(*e) for e in S.J))
        wrong = S.inject(lift(data, mask, [0] * n))
        assert not holds(wrong, matching(S.H))
        print("off slice", S.H, sum(x), sum(y), flush=True)


if __name__ == "__main__":
    common = public(10)
    controls(common)
    compare(common)
