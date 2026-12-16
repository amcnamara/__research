"""Two taps per clock tick on the actual earlier list. No consensus
or satisfiability predicate is supplied. Bank one, peeling degree zero."""

from itertools import combinations, pairwise, product
from random import Random

from checking_all_the_signs_with_no_fixed_site import make
from checking_each_bit_used_to_keep_one_pair_answer import oracle
from choosing_one_pair_on_a_fixed_matching_of_positive_triples import (
    avoid,
    clause,
    holds,
    matching,
)
from computing_a_safe_pair_by_ordering_two_earlier_links import (
    Circuit,
    Tape,
    extend,
    raw,
    recover,
    reply,
    schedule,
)
from forcing_every_full_pair_to_read_distant_signs import design, example, support
from keeping_the_same_signed_matching_through_the_last_pair_reply import Setup, template


def literal(n):
    return [1] * n + [0]


def serial(e):
    i, j, a, b = e
    return [1] + literal(i) + literal(j) + [a, b]


def addresses():
    hits = 0
    for i, j in combinations(range(25), 2):
        for a, b in product(range(2), repeat=2):
            e = i, j, a, b
            for k, x in enumerate(serial(e)):
                assert raw(e, k) == x
                hits += 1
    print("address", hits)


def template3(mask):
    F = template(3)
    q = 3 + len(F)
    paths = {i: [] for i in range(1, q + 1)}
    k = 6 * q
    taps = []
    for i, (a, b, c) in enumerate(F):
        p = i + 4
        taps.append(k + 3)
        for x in [a, b, p if mask >> i & 1 else -p, a, c, -p]:
            k += 1
            paths[abs(x)].append(k if x > 0 else -k)
    J = []
    for i, P in paths.items():
        a = 6 * i - 5
        paths[i] = [a, a + 3, a + 4, *P, -a - 1, -a - 2, -a - 5]
        J.extend(avoid(x, -y) for x, y in pairwise(paths[i]))
    return Setup(k, q, tuple(J), paths, {}, tuple(taps))


def small():
    """Eight programmed triples on three names. Circuit for this bounded
    example only. Use the first primary assignment not excluded."""
    C = Circuit([], {})
    valid = C.use(-1, -1, 15)
    zero = C.use(-1, -1, 0)
    heads = [zero] * 3
    for j, R in enumerate(template(3)):
        # R fails at exactly one primary vector
        take = C.use(valid, -1 - j, 4)
        valid = C.use(valid, -1 - j, 8)
        for i, x in enumerate(R):
            if x < 0:
                heads[i] = C.use(heads[i], take, 14)
    C.outputs = {i + 1: v for i, v in enumerate(heads)}
    for j, (a, b, _) in enumerate(template(3)):
        pair = C.use(C.outputs[abs(a)], C.outputs[abs(b)], 1 << (2 * (a < 0) + (b < 0)))
        C.outputs[j + 4] = C.use(-1 - j, pair, 8)
    return C


def sums(n, B, G):
    """Static equations are public. No right-side bit is used in compilation."""
    C = Circuit([], {})
    for i in range(3):
        for j, r in enumerate(B):
            v = [-1 - i * n - k for k in support(r)]
            p = v[0]
            for z in v[1:]:
                p = C.plus(p, z)
            C.outputs[1 + i * n + j] = p
    for x, y, w in G.gates:
        C.outputs[w] = C.plus(C.outputs[x], C.outputs[y])
    return C


def run(S, C, job, sample=False):
    B, E = extend(S, len(C.gates))
    seq, boundary, pos = job
    W = Tape(B.H, B.J)
    parents = list(range(B.H))

    def rep(x):
        while parents[x] != x:
            parents[x] = parents[parents[x]]
            x = parents[x]
        return x

    def fresh(e):
        i, j = map(rep, e[:2])
        assert i != j
        parents[j] = i

    for e in B.J:
        fresh(e)
    for tick, row in enumerate(seq):
        a = reply(row, W)
        fresh(a)
        W.add(a)
        if tick + 1 == boundary:
            assert W.pos[-1] == pos
            assert sorted(E) == sorted(W.J[len(B.J) :])
    assert W.reads == 2 * len(seq)
    if sample:
        # Check selected actual prefixes independently, including marker
        # contacts and the unary length changes at the ordered joins.
        for j in [0, 1, 2, boundary - 1, boundary, len(seq) - 1]:
            a, b, G = seq[j]
            physical = literal(B.H)
            for h in W.J[: len(B.J) + j]:
                physical.extend(serial(h))
            physical.append(0)

            def ref(t, physical=physical):
                return physical[abs(t) - 1] ^ (t < 0)

            assert G[2 * ref(a) + ref(b)] == W.J[len(B.J) + j]
    v = recover(B.H, W.J)
    if v is not None:
        assert holds(v, matching(B.H)) and holds(v, (clause(*u) for u in (*B.J, *E)))
    return v, W.J, W.pos[-1]


def all_small():
    C = small()
    Z, E = extend(template3(0), len(C.gates))
    job = schedule(Z, E, Z.switched, C)
    seq, stop, _ = job
    seen = set()
    widths = set()
    for mask in range(256):
        S = template3(mask)
        y, J, l = run(S, C, job, mask == 170)
        valid = tuple(
            x
            for x in product(range(2), repeat=3)
            if holds(x, [r for i, r in enumerate(template(3)) if mask >> i & 1])
        )
        assert bool(valid) == (y is not None)
        if valid:
            assert S.extract(y)[:3] in valid
        seen.add(tuple(J[len(Z.J) : len(Z.J) + stop]))
        widths.add(l)
    print(
        "universal",
        Z.H,
        len(Z.J),
        len(C.gates),
        stop,
        len(seq),
        len(seen),
        sorted(widths),
        flush=True,
    )


def heavy(n, attempts):
    A, B, d = example(n, attempts)
    G = design(A)
    C = sums(n, B, G)
    Z, E = extend(make(G, 0), len(C.gates))
    job = schedule(Z, E, Z.switched[::8], C)
    print(
        "plan",
        n,
        d,
        Z.H,
        len(Z.J),
        len(C.gates),
        len(E),
        len(job[0]),
        job[2],
        flush=True,
    )
    for r in (0, (1 << (3 * n)) - 1, Random(2451).getrandbits(3 * n)):
        S = make(G, r)
        y, J, extent = run(S, C, job)
        assert y[: S.H] == S.inject(oracle(A, B, G, r))
        # The midpoint history is literally the canonical list up to order.
        first = len(Z.J)
        diff = sum(e != g for e, g in zip(J[first : first + len(E)], E, strict=True))
        print("signed", n, len(J), diff, J[first + len(E)], extent, flush=True)


if __name__ == "__main__":
    addresses()
    all_small()
    heavy(63, 128)
    heavy(131, 12)
