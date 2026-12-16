"""Make the first target unique on every sign vector. Only one probe per
turn is required to compute the replies. No crossover to a second path
is possible before the history has revealed a long parity.
"""

from itertools import pairwise, product
from math import isqrt
from random import Random

from checking_all_the_signs_with_no_fixed_site import make
from checking_each_bit_used_to_keep_one_pair_answer import oracle
from checking_the_two_inspections_at_each_live_step import small, sums
from choosing_one_pair_after_reading_one_history_bit import (
    core,
    disjunctions,
    inspect,
    program,
    sweep,
    write,
)
from choosing_one_pair_on_a_fixed_matching_of_positive_triples import (
    avoid,
    clause,
    holds,
    matching,
)
from computing_a_safe_pair_by_ordering_two_earlier_links import Tape
from forcing_every_full_pair_to_read_distant_signs import design, example
from keeping_the_same_signed_matching_through_the_last_pair_reply import Setup, template


def locked(S, count):
    assert S.H % 6 == 0
    H = 4608 * (1 + isqrt((S.H + 6 * (4 * count + 1) - 1) // 4608)) ** 2

    # Add copies tied to x through the matching and the order on
    # each individual pair. Join those copies only in the suffix.
    def rename(x):
        j = abs(x)
        return x + (1 if x > 0 else -1) * (H - 6) * (
            int(4 <= j <= 6) - int(H - 2 <= j <= H)
        )

    inside = []
    pairs = []
    for a in range(S.H + 1, H, 6):
        inside.extend([-a, -a - 1, a + 3, a + 4])
        pairs.extend([a + 2, -a - 5])
    P = S.paths.copy()
    P[1] = list(map(rename, P[1][:3] + inside + P[1][3:] + pairs))
    assert P[1][0] == 1 and P[1][-1] == -6
    E, J = [], []
    d = len(P[1]) - len(pairs)
    for i, Q in P.items():
        for k, (x, y) in enumerate(pairwise(Q), start=1):
            row = avoid(x, -y)
            if i == 1 and k >= d and (k - d) % 2 == 0:
                E.append(row)
            else:
                J.append(row)
    assert len(J) + len(E) == H - S.n and len(E) >= 4 * count + 1
    assert all(b[0] == a[0] + 6 and b[1] == a[1] + 6 for a, b in pairwise(E[1:]))
    return Setup(H, S.n, tuple(J), P, {}, S.switched), E


def tied():
    for x, a, b in product(range(2), repeat=3):
        assert ((a <= b) and (not x or a) and (x or not b)) == (x == a == b)
    # Test all proper source sign inputs. Even before any writes the
    # two fresh literals are uniquely determined at each true word.
    C = disjunctions(small())
    Z, E = locked(core(3, 0), len(C.gates))
    plan, refs, pos = write(Z, E, Z.switched, C)
    rows = list(program(plan, [refs[i] for i in Z.paths]))
    accepted = 0
    for mask in range(256):
        S, A = locked(core(3, mask), len(C.gates))
        assert A == E
        W = Tape(S.H, S.J)
        for row in rows:
            W.add(inspect(W, row))
        assert len(rows) == W.reads and W.pos[len(S.J) + len(E)] == pos
        assert sorted(W.J[len(S.J) : len(S.J) + len(E)]) == sorted(E)
        s = [W.read(refs[i]) for i in S.paths]
        y = S.inject(s)
        assert holds(y, (clause(*e) for e in W.J))
        if holds(y, matching(S.H)):
            accepted += 1
            assert holds(s[:3], [t for i, t in enumerate(template(3)) if mask >> i & 1])
        else:
            assert mask == 255
    print("sources", Z.H, len(Z.J), len(E), len(rows), accepted, flush=True)


def measured(n, attempts):
    A, B, d = example(n, attempts)
    G = design(A)
    D = disjunctions(sums(n, B, G))
    Z, E = locked(make(G, 0), len(D.gates))
    plan, refs, pos = write(Z, E, Z.switched[::8], D)
    H = Z.H
    outs = [refs[i] for i in Z.paths]
    del Z
    for r in (0, (1 << (3 * n)) - 1, Random(2451).getrandbits(3 * n)):
        S, P = locked(make(G, r), len(D.gates))
        assert P == E
        del P
        W = Tape(H, S.J)
        for row in plan:
            W.add(inspect(W, row))
        assert W.reads == len(E) and W.pos[-1] == pos
        assert sorted(E) == sorted(W.J[len(S.J) :])
        expected = oracle(A, B, G, r)
        y = S.inject(expected)
        assert holds(y, matching(H)) and holds(y, (clause(*a) for a in W.J))
        bits = [W.read(refs[i]) for i in S.paths]
        assert bits == [expected[i - 1] for i in S.paths]
        for i in range(S.n - 1):
            for j in {i + 1, S.n - 1}:
                e = inspect(W, sweep(outs, i, j))
                assert y[e[0]] == 1
        print("locked", n, d, H, len(S.J), len(E), pos, sum(bits), flush=True)
        del S, W, y


if __name__ == "__main__":
    tied()
    measured(63, 128)
