"""One signed prohibition per pair. The exclusion callback is conditional.

The unconditional steps use binary satisfiability, maintain the public pair
positions and verify final words. No conclusion follows from callback failure.
"""

from itertools import combinations, product
from math import comb

from checking_matching_requests_without_the_construction_labels import shuffle
from implication_pair_selection import solve_binary
from keeping_one_unseen_release_in_the_ternary_strip import Paired, identify
from programming_a_single_ternary_strip_by_matching_requests import encode, pad
from recovering_the_clause_matrix_of_a_single_ternary_strip import probe, recover
from releasing_one_vertex_of_a_programmed_matching import Model, valid

pairs = tuple(product(range(2), repeat=2))


def clause(i, j, u, v):
    return ((1 - 2 * u) * (i + 1), (1 - 2 * v) * (j + 1))


def list_up_to(n, A, cap, pins=()):
    """At most cap words. Prune dead subtrees by the implication graph."""
    stack = [list(pins)]
    out = []
    while stack and len(out) < cap:
        prefix = stack.pop()
        w = solve_binary(n, A, prefix)
        if w is None:
            continue
        present = set(map(abs, prefix))
        k = next((i for i in range(1, n + 1) if i not in present), None)
        if k is None:
            out.append(tuple(int(i in w) for i in range(1, n + 1)))
        else:
            stack.extend((prefix + [k], prefix + [-k]))
    return out


def core(n, full, width):
    todo = set(range(n))
    adj = [set() for _ in range(n)]
    for i, j in full:
        adj[i].add(j)
        adj[j].add(i)
    while True:
        v = next((i for i in sorted(todo) if len(todo & adj[i]) <= width), None)
        if v is None:
            return tuple(p for p in full if set(p) <= todo)
        todo.remove(v)


def search(n, check, predict, *, bank=1, width=0, log=None):
    """With verified bank size and width, use at most one turn per pair.

    predict(history,eligible,witnesses) suggests (i,j,u,v) to exclude.
    The caller must supply its polynomial bound and the live-side guarantee.
    Refuse on invalid moves. The code never certifies NO from a prediction.
    """
    assert bank >= 1 and width >= 0
    A = []
    history = []
    if log is None:
        log = []
    for _ in range(comb(n, 2) + 1):
        full = {}
        small = None
        for i, j in combinations(range(n), 2):
            W = {
                b: list_up_to(n, A, bank, [-v for v in clause(i, j, *b)]) for b in pairs
            }
            if all(W.values()):
                full[i, j] = W
                if small is None:
                    small = next(((i, j, *b) for b in pairs if len(W[b]) < bank), None)
        eligible = core(n, full, width)
        if not eligible:
            lim = 1 + n * (1 << width)
            rest = list_up_to(n, A, lim + 1)
            assert len(rest) <= lim
            log.append(("finish", len(rest)))
            return next((y for x in rest if (y := check(x))), None)
        if small is not None:
            i, j, u, v = small
            for x in full[i, j][u, v]:
                if y := check(x):
                    log.append(("small hit", small))
                    return y
            move = small
            log.append(("small", small))
        else:
            move = predict(tuple(history), eligible, full)
            if (
                type(move) is not tuple
                or len(move) != 4
                or any(type(x) is not int for x in move)
                or move[:2] not in eligible
                or move[2:] not in pairs
            ):
                return
            log.append(("ask", move, len(eligible)))
        history.append(move)
        A.append(clause(*move))
    raise AssertionError("a prohibited pattern returned")


def positions(R):
    P = R.program
    back = {j: i for i, j in R.names.items()}

    def event(row, col, z):
        e = probe(P.shape, row, col)
        option = P.options[e][(-z) % 3]
        b, mask = P.M.local[option]
        return back[P.M.source.cores[option].sites[b.bit_length() - 1]] * (
            -1 if b & mask else 1
        )

    return event


def bans(R, sites):
    """Give actual signed names, with their polarity set to exclude."""
    P = R.program
    event = positions(R)
    size = P.B // 2
    at = len(P.rows) - 2 * size
    table = {}
    for i, j in combinations(range(len(sites)), 2):
        x, y = sites[i], sites[j]
        assert 0 <= x < y < size
        for u, v in pairs:
            if u == v:
                a, c, z = x, y, u + v
            else:
                a, c, z = y, size + x, v + 1 - u
            assert P.rows[at + a] == P.rows[at + size + a] == {a, a + size}
            assert P.signs[at + a] == 1 and P.signs[at + size + a] == -1
            table[i, j, u, v] = -event(at + a, c, z)
    assert len({abs(a) for a in table.values()}) == len(table)
    return table


def on_print(D, predict, *, bank=1, width=0):
    """Public program with fixed prescribed swaps. Reconstruct release names.

    Return W,Z,J where W satisfies D, the last release pins Z and every
    retained prohibition in J. Z and J can also use four clauses per pin.
    """
    R = recover(D)
    if not R or R.program.fixed or not (data := identify(R.program)) or data[1]:
        return
    A = data[0]
    M = A.M
    _, _, _, loc = A.matrix()
    event = positions(R)
    Z = [event(a, c, 0) for a, c in loc[: A.length]]
    table = bans(R, [M.digits[M.h + i][0] - 1 for i in range(M.h)])
    log = []

    def lift(x, early):
        w = A.whole([int(i == early) for i in range(A.length)], list(x))
        if not w:
            return
        B = [w[j + 1] for j in range(M.B)]
        W = R.lift(B + [1 - t for t in B])
        assert W and all(
            (W[abs(k)] == (k > 0)) == (i != early) for i, k in enumerate(Z)
        )
        return W

    def call(history, eligible, tuples):
        J = [table[h] for h in history]

        def earlier(x, i):
            assert 0 <= i < len(Z)
            W = lift(x, i)
            assert W and all(W[abs(k)] == (k > 0) for k in J)
            return W

        return predict(D, Z, J, table, eligible, tuples, earlier)

    W = search(M.h, lambda x: lift(x, None), call, bank=bank, width=width, log=log)
    if W:
        J = [table[r[1]] for r in log if r[0] in ("ask", "small")]
        assert all(W[abs(k)] == (k > 0) for k in J)
        return W, Z, J


def physical(seed):
    # Just the complementary rows, so all target choices are available.
    # Read every pair polarity without the construction map.
    n = 3
    dual = [{i, n + i} for i in range(n)]
    C, J, _ = encode(2 * n, [1] * n + [-1] * n, dual + dual, seed)
    D, _ = shuffle(pad(C, J), seed + 22)
    R = recover(D)
    assert R
    names = bans(R, list(range(n)))
    print("read", seed, len(D), list(names.values()), flush=True)
    pop = []
    for x in product(range(2), repeat=n):
        W = R.lift(list(x) + [1 - i for i in x])
        pos = [
            (i, j, u, v) for (i, j, u, v), k in names.items() if W[abs(k)] == (k > 0)
        ]
        assert set(pos) == {a for a in names if (x[a[0]], x[a[1]]) != a[2:]}
        use = [names[i, j, 1, 1] for i, j in combinations(range(n), 2)]
        if sum(x) <= 1:
            pop.append(x)
            Y = W | dict.fromkeys(range(len(W) + 1, len(W) + 2 * len(use) + 1), 0)
            assert valid(Y, pad(D, use))
        else:
            assert any(W[abs(k)] != (k > 0) for k in use)
    assert len(pop) == n + 1
    print("thin", seed, len(D) + 4 * len(use), pop, flush=True)


def forced(target):
    # An implication cycle with one further disjunction fixes its
    # seven bits. The last bit is free on both sides.
    return [(-i, i % 7 + 1) for i in range(1, 8)] + [(1, 2) if target else (-1, -2)]


def safe_reader(n, clauses):
    """Unconditional for a binary source. Test one proposed exclusion."""

    def take(history, eligible, tuples):
        A = clauses + [clause(*p) for p in history]
        i, j = eligible[0]
        assert len(tuples[i, j]) == 4
        if solve_binary(n, A + [clause(i, j, 1, 1)]) is not None:
            return i, j, 1, 1
        return i, j, 0, 0

    return take


def arithmetic():
    from collections import Counter

    for answer in (0, 1):
        F = forced(answer)
        M = Model(2, F)
        A = Paired(M, 4)
        n = M.h
        wild = [1, 0, 0, 0]
        zero = [0] * 4
        images = Counter()
        for x in product((0, 1), repeat=n):
            w = A.whole(wild, list(x))
            assert w and tuple(w[z[0]] for z in M.digits[n:]) == x
            live = bool(A.whole(zero, list(x)))
            images[x[:2], live] += 1
        assert (
            images[(answer, answer), True] == 2
            and sum(c for (_, y), c in images.items() if y) == 2
        )
        assert all(images[b, False] + images[b, True] == 64 for b in pairs)

        # Excluding 11 throughout works on exactly one of the two sources.
        def decide(x, A=A, zero=zero):
            return A.whole(zero, list(x))

        def tied(history, eligible, tuples):
            return (*eligible[0], 1, 1)

        path = []
        W = search(n, decide, tied, log=path)
        assert bool(W) == (not answer) and path[-1] == ("finish", 9) and len(path) == 29
        for bank, width in ((1, 0), (2, 1), (6, 2)):
            path = []
            assert search(
                n, decide, safe_reader(n, F), bank=bank, width=width, log=path
            )
            print(
                "cycle",
                answer,
                "bank",
                bank,
                "width",
                width,
                Counter(y[0] for y in path),
                path[-1],
                flush=True,
            )
    # Inconsistent instance and a syntactically bad proposal never yield a word.
    bad = [(1, 1), (-1, -1)]
    assert search(8, lambda _: False, safe_reader(8, bad)) is None
    assert search(8, lambda _: False, lambda *_: (0, 0, 1, 1)) is None
    assert search(8, lambda _: False, lambda *_: 1) is None


def all_histories():
    # Every four-coordinate partial list, allowing one exclusion per pair.
    n = 4
    counts = [0] * 4
    peak = [0] * 4
    for choices in product((None,) + pairs, repeat=6):
        A = [
            clause(i, j, *b)
            for (i, j), b in zip(combinations(range(n), 2), choices, strict=True)
            if b
        ]
        rest = list_up_to(n, A, 17)
        expected = {
            x for x in product(range(2), repeat=n) if valid(dict(enumerate(x, 1)), A)
        }
        assert set(rest) == expected
        full = [
            (i, j)
            for i, j in combinations(range(n), 2)
            if len({(x[i], x[j]) for x in rest}) == 4
        ]
        width = next(d for d in range(n) if not core(n, full, d))
        counts[width] += 1
        peak[width] = max(peak[width], len(rest))
        assert len(rest) <= 1 + n * (1 << width)
    print("histories", sum(counts), counts, peak, flush=True)


if __name__ == "__main__":
    arithmetic()
    all_histories()
    for seed in (37, 38):
        physical(seed)
