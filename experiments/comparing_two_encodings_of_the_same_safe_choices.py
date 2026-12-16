"""Change only the history serialization. Keep H, the input history and
the spare-link list of the one-probe computation. Give every name the
fixed width ceil(log2 H). Both tables inspect history bits only."""

from random import Random

from checking_all_the_signs_with_no_fixed_site import make
from checking_each_bit_used_to_keep_one_pair_answer import oracle
from checking_the_two_inspections_at_each_live_step import small, sums
from choosing_one_pair_after_reading_one_history_bit import (
    core,
    disjunctions,
    inspect,
    sweep,
    write,
)
from choosing_one_pair_on_a_fixed_matching_of_positive_triples import (
    clause,
    holds,
    matching,
)
from computing_a_safe_pair_by_ordering_two_earlier_links import Tape
from forcing_every_full_pair_to_read_distant_signs import design, example
from ordering_links_when_the_first_true_word_is_already_unique import locked


def packed(edge, k):
    i, j, a, b = edge
    return i + (j << k) + (a << (2 * k)) + (b << (2 * k + 1))


def address(index, width, offset, flip):
    assert 0 <= offset < width
    return (width * index + offset + 1) * (1 - 2 * flip)


def fixed(S, E, taps, C):
    k = (S.H - 1).bit_length()
    width = 2 * k + 2
    names = {p - 1: -i - 1 for i, p in enumerate(taps)}
    ref = {}
    for index, (i, j, a, b) in enumerate(S.J):
        for y, m, x in ((i, 2 * k, a), (j, 2 * k + 1, b)):
            if y in names:
                ref.setdefault(names[y], address(index, width, m, x))
    rows = []
    for s, (i, j, flags) in enumerate(C.gates):
        a, b = E[2 * s : 2 * s + 2]
        aa, bb = packed(a, k), packed(b, k)
        t = (aa ^ bb).bit_length() - 1
        ref[s] = address(len(S.J) + len(rows), width, t, (aa >> t) & 1)
        for z in range(2):
            rows.append(
                (
                    ref[i],
                    ref[j],
                    tuple((a, b)[z ^ ((flags >> u) & 1)] for u in range(4)),
                )
            )
    for a in E[2 * len(C.gates) :]:
        rows.append((ref[-1], ref[-1], (a,) * 4))
    return rows, [ref[C.outputs[i]] for i in S.paths]


def compare(S, E, plan, unary, expected, all_pairs):
    rows, refs = plan
    other, names, pos = unary
    W = Tape(S.H, S.J)
    k = (S.H - 1).bit_length()
    out = list(S.J)

    def read(p):
        index, offset = divmod(abs(p) - 1, 2 * k + 2)
        return ((packed(out[index], k) >> offset) & 1) ^ (p < 0)

    for (u, v, replies), row in zip(rows, other, strict=True):
        out.append(replies[2 * read(u) + read(v)])
        W.add(inspect(W, row))
    assert W.reads == len(E) and W.pos[-1] == pos
    assert sorted(W.J[len(S.J) :]) == sorted(E) == sorted(out[len(S.J) :])
    chosen = [read(p) for p in refs]
    assert chosen == [W.read(names[i]) for i in S.paths]
    q = len(chosen)
    signs = [names[u] for u in S.paths]
    joins = []
    for i in range(q - 1):
        for j in range(i + 1, q) if all_pairs else sorted({i + 1, q - 1}):
            p, a, b = sweep(refs, i, j)
            joins.append((a, b)[read(p)])
            assert joins[-1] == inspect(W, sweep(signs, i, j))
    if expected is not None:
        assert chosen == [expected[i - 1] for i in S.paths]
        w = S.inject(expected)
    else:
        w = S.inject(chosen)
    assert holds(w, (clause(*e) for e in out)) and holds(w, (clause(*e) for e in joins))
    return holds(w, matching(S.H)), out != W.J


def tiny():
    C = small()
    D = disjunctions(C)
    S, E = locked(core(3, 0), len(D.gates))
    F = fixed(S, E, S.switched, C)
    U = write(S, E, S.switched, D)
    yes, changed = 0, 0
    for mask in range(256):
        S, V = locked(core(3, mask), len(D.gates))
        assert E == V
        ok, diff = compare(S, E, F, U, None, True)
        assert ok == (mask != 255)
        yes += ok
        changed += diff
    print("source", S.H, len(E), yes, changed, flush=True)


def large():
    A, B, d = example(63, 128)
    G = design(A)
    C = sums(63, B, G)
    D = disjunctions(C)
    S, E = locked(make(G, 0), len(D.gates))
    F = fixed(S, E, S.switched[::8], C)
    U = write(S, E, S.switched[::8], D)
    del S
    for r in (0, (1 << 189) - 1, Random(2451).getrandbits(189)):
        S, V = locked(make(G, r), len(D.gates))
        assert V == E
        del V
        ok, diff = compare(S, E, F, U, oracle(A, B, G, r), False)
        assert ok
        print("signed", S.H, d, len(E), len(C.gates), len(D.gates), diff, flush=True)
        del S


if __name__ == "__main__":
    tiny()
    large()
