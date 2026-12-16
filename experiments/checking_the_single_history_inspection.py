"""One bit measured per actual turn. Explicit small tables and a distributed
triangular sweep at large width. The unary strings are addressed by runs.
"""

from itertools import combinations, product
from random import Random

from checking_all_the_signs_with_no_fixed_site import make
from checking_each_bit_used_to_keep_one_pair_answer import oracle
from checking_the_two_inspections_at_each_live_step import (
    literal,
    serial,
    small,
    sums,
    template3,
)
from choosing_one_pair_after_reading_one_history_bit import (
    Circuit,
    core,
    disjunctions,
    inspect,
    layout,
    program,
    sweep,
    template,
    write,
)
from choosing_one_pair_on_a_fixed_matching_of_positive_triples import (
    clause,
    holds,
    matching,
)
from computing_a_safe_pair_by_ordering_two_earlier_links import Tape, span
from forcing_every_full_pair_to_read_distant_signs import design, example


def truth():
    C = Circuit([(-1, -2, k) for k in range(16)], {i: i for i in range(16)})
    D = disjunctions(C)
    Z, E = layout(core(3, 0), len(D.gates))
    turns, refs, pos = write(Z, E, Z.switched, D)
    for x, y in product(range(2), repeat=2):
        S, _ = layout(core(3, x + 2 * y), len(D.gates))
        W = Tape(S.H, S.J)
        for row in turns:
            W.add(inspect(W, row))
        assert W.reads == len(turns) and W.pos[-1] == pos
        assert [W.read(ref) for ref in refs.values()] == [
            (i >> (2 * x + y)) & 1 for i in range(16)
        ]
    print("truth", 16, len(D.gates))


def explicit():
    D = disjunctions(small())
    Z, E = layout(core(3, 0), len(D.gates))
    write_rows, refs, pos = write(Z, E, Z.switched, D)
    taps = [refs[i] for i in Z.paths]
    rows = list(program(write_rows, taps))
    full = set()
    schedules = set()
    sizes = set()
    cnt = 0
    for mask in range(256):
        P = core(3, mask)
        assert P == template3(mask)
        S, A = layout(P, len(D.gates))
        assert A == E
        W = Tape(S.H, S.J)
        q = S.n
        switches = []
        first = len(S.J)
        offset = first + len(E)
        for k, row in enumerate(rows):
            if mask == 170 and k in [0, 1, 2, 3, 4, len(E) - 1, len(E), len(rows) - 1]:
                physical = bytearray(literal(S.H))
                for edge in W.J:
                    physical.extend(serial(edge))
                physical.append(0)
                assert physical[abs(row[0]) - 1] ^ (row[0] < 0) == Tape(S.H, W.J).read(
                    row[0]
                )
            a = inspect(W, row)
            W.add(a)
            if k + 1 == len(E):
                assert W.pos[-1] == pos and sorted(E) == sorted(W.J[first:])
                schedules.add(tuple(W.J[first : first + 4 * len(D.gates)]))
        assert W.reads == len(rows)
        sizes.add(W.pos[-1])
        joins = W.J[offset:]
        for (i, j), e in zip(combinations(range(q), 2), joins, strict=True):
            a, b = sweep(taps, i, j)[1:]
            assert span(a) == span(b) and e in (a, b)
            if j == i + 1:
                switches.append(int(e == b))
            assert switches[i] == int(e == b)
            # Direct completions of all four relaxed patterns at a prefix.
            # Enumerate logical witnesses once per distinct earlier row vector.
            tag = (tuple(switches), i, j)
            if tag not in full:
                full.add(tag)
                for x, y in product(range(2), repeat=2):
                    vals = switches[:i] + [x] + [1 - switches[i]] * (q - i - 1)
                    vals[j] = y
                    for lo, hi, _, _ in joins[: joins.index(e)]:
                        assert (vals[lo // 6] ^ (lo % 6 == 5)) or (
                            vals[hi // 6] ^ (hi % 6 == 5)
                        )
                    cnt += 1
        # Reconstruct from the joins alone, trying both final-path bits.
        ok = set()
        for z in range(2):
            x = tuple(switches + [z])
            w = S.inject(x)
            if holds(w, matching(S.H)) and holds(w, (clause(*e) for e in W.J)):
                ok.add(x[:3])
        valid = {
            x
            for x in product(range(2), repeat=3)
            if holds(x, [r for i, r in enumerate(template(3)) if mask >> i & 1])
        }
        assert bool(valid) == bool(ok) and ok <= valid
    print(
        "matching",
        Z.H,
        len(Z.J),
        len(D.gates),
        len(E),
        len(rows),
        len(schedules),
        cnt,
        sorted(sizes),
        flush=True,
    )


def heavy(n, attempts):
    A, B, t = example(n, attempts)
    G = design(A)
    D = disjunctions(sums(n, B, G))
    Z, E = layout(make(G, 0), len(D.gates))
    turns, refs, pos = write(Z, E, Z.switched[::8], D)
    outs = [refs[i] for i in Z.paths]
    q = Z.n
    print(
        "size",
        n,
        t,
        Z.H,
        len(Z.J),
        len(D.gates),
        len(E),
        q * (q - 1) // 2,
        pos,
        flush=True,
    )
    for r in (0, (1 << (3 * n)) - 1, Random(2451).getrandbits(3 * n)):
        S, Anew = layout(make(G, r), len(D.gates))
        assert Anew == E
        W = Tape(S.H, S.J)
        for row in turns:
            W.add(inspect(W, row))
        assert W.reads == len(E) and W.pos[-1] == pos
        assert sorted(E) == sorted(W.J[len(S.J) :])
        expected = oracle(A, B, G, r)
        v = [expected[i - 1] for i in S.paths]
        w = S.inject(expected)
        assert holds(w, matching(S.H)) and holds(w, (clause(*e) for e in W.J))
        # Each sweep row i uses the same address for every j>i. Test
        # both ends. No quadratic matching list is materialized here.
        count = 0
        for i in range(q - 1):
            for j in sorted({i + 1, q - 1}):
                row = sweep(outs, i, j)
                e = inspect(W, row)
                assert e == row[1 + v[i]] and w[e[0]] == 1
                assert span(row[1]) == span(row[2])
                count += 1
        assert W.reads == len(E) + count
        diff = sum(x != y for x, y in zip(E, W.J[len(S.J) :], strict=True))
        print(
            "orders",
            n,
            diff,
            count,
            W.pos[-1] + (6 * (q - 1) + 10) * q * (q - 1) // 2,
            flush=True,
        )


if __name__ == "__main__":
    truth()
    explicit()
    heavy(63, 128)
    heavy(131, 12)
