"""Choose a signed prohibition after two common legal replies.

The reader sees width, history length and addressed bits in the supplied
signed inventory. There is no saved solution. Reuse of identical transcripts
in larger *tests* is explicit. The rule itself reruns the polynomial search
on every relevant turn. The physical tails are represented by their exact
offsets, as in reading_one_bit_from_the_current_signed_pair_bank.
"""

from itertools import product
from math import isqrt
from random import Random

import sifting_live_prefixes_with_products_of_unfinished_clauses as binary
import testing_parity_equations_on_unfinished_clause_products as odd
from reading_one_bit_from_the_current_signed_pair_bank import End, pack, satisfies


def decode(H, turn, tape):
    """No printed literals or source length supplied separately."""
    t = isqrt(H // 512)
    assert t >= 3 and H == 512 * t * t and 0 <= turn < H - 1
    end = End(H)

    def bit(r, v):
        return tape(end.right(turn, ("source", r, v)))

    if bit(0, -1) and bit(0, 1):
        return t - 3, []
    n = next(i for i in range(t) if bit(0, -i - 1))
    C = []
    pending = False
    for r in range(2 * t):
        if bit(r, -1) and bit(r, 1):
            break
        true = [v for i in range(1, n + 1) for v in (i, -i) if bit(r, v)]
        if not true:
            if not pending:
                C.append([])
            pending = not pending
        else:
            assert not pending and len(true) == 1
            C[-1].append(true[0])
    assert not pending and n + sum(1 + len(c) for c in C) + 3 == t
    return n, [tuple(c) for c in C]


def labels(n, C, t, solve):
    D = t * t + t
    a = solve(n, C)
    if a is None:
        return {}, False
    w = a[1]
    if len(w) != n or not binary.verifies(C, w):
        return {}, False
    x = dict(enumerate(w))
    step = 1 + sum(map(len, C))
    for j, c in enumerate(C):
        i = n + j * step
        x[i] = 0
        for v in c:
            x[i + 1] = int(x[i] or w[abs(v) - 1] == int(v > 0))
            i += 1
        assert i < D and x[i]
    origin = x.get(0, 0)
    # First site always carries label zero. If origin is one
    # the witness uses the constant logical value one on the path.
    return {i: b ^ origin for i, b in x.items()}, True


def edge(D, u, y):
    """u-th command, y = label on primary or flag site u//2."""
    if u >= 2 * D:
        return u, u + 1, 1, 0
    j = u // 2
    if u % 2:
        return j, D + j + 1, y ^ 1, 0
    return j, D + j, y, 1


def read(H, turn, tape, solve):
    t = isqrt(H // 512)
    D = t * t + t
    if turn < 2 or turn >= 2 * D:
        return edge(D, turn, 0)
    n, C = decode(H, turn, tape)
    Y, _ = labels(n, C, t, solve)
    return edge(D, turn, Y.get(turn // 2, 0))


def order(n):
    v = [1, 5, 4, 8] if n >= 8 else []
    return v[:2] + [i for i in range(1, n + 1) if i not in v] + v[2:]


def solve2(n, C):
    return binary.cross(n, C, order(n), 1)


def solve3(n, C):
    return odd.cross(n, C, order(n), 1)


def solve22(n, C):
    return binary.cross(n, C, order(n), 2)


def solve32(n, C):
    return odd.cross(n, C, order(n), 2)


class Calls:
    def __init__(self, n, C):
        self.H, self.P = pack(n, C)
        self.end = End(self.H)
        self.t = isqrt(self.H // 512)
        self.D = self.t * self.t + self.t
        self.queries = 0
        self.samples = 0

    def run(self, u):
        self.samples += 1

        def tape(off):
            tag, r, v = self.end.decode(u, off)
            assert tag == "source" and 0 <= r < 2 * self.t and 0 < abs(v) <= self.D
            self.queries += 1
            return int(v in (self.P[r] if r < len(self.P) else (-1, 1)))

        return tape

    def scores(self, Y):
        """Exactly the distinct restrictions of all H+1 logical thresholds."""
        R = sorted({abs(v) - 1 for c in self.P for v in c})
        x = [0] * (max(R, default=-1) + 1)
        for i in R:
            x[i] = Y.get(i, 0)
        hits = []
        for i in [None, *reversed(R)]:
            if i is not None:
                x[i] ^= 1
            if satisfies(self.P, x):
                hits.append(tuple(x))
        return hits

    def test(self, n, C, solve, full=False):
        n0, C0 = decode(self.H, 2, self.run(2))
        assert n0 == n and list(map(tuple, C)) == C0
        Y, ok = labels(n0, C0, self.t, solve)
        P = self.P
        H, D = self.H, self.D
        # Test all nonconstant replies in the smaller cases. Larger
        # runs use one decoder run shared between turns and fresh scans
        # at the ends, near flags and in the interior.
        use = (
            set(range(2 * D))
            if full
            else {0, 1, 2, 3, 4, D, D + 1, 2 * D - 2, 2 * D - 1}
        )
        if not full:
            j = max([abs(v) - 1 for c in P for v in c] + [0])
            use.update([2 * j, 2 * j + 1])
        use.update([2 * D, H - 3, H - 2])
        for u in sorted(use):
            assert read(H, u, self.run(u), solve) == edge(D, u, Y.get(u // 2, 0))
        cuts = self.scores(Y)
        assert not ok or cuts
        for x in cuts:
            assert all(any(x[abs(v) - 1] == int(v > 0) for v in c) for c in C)
        if full:
            # Independent end-to-end list of growing path components.
            last = D
            for u in range(H - 1):
                i, j, s, r = edge(D, u, Y.get(u // 2, 0))
                assert i < j < H and last in (i, j)
                new = j if last == i else i
                assert new == (
                    u // 2
                    if u < 2 * D and u % 2 == 0
                    else D + u // 2 + 1
                    if u < 2 * D
                    else u + 1
                )
                assert (s if last == i else r) == 1 - Y.get(last, 0)
                assert (s if new == i else r) == Y.get(new, 0)
                last = new
        return Y, ok, cuts


def random_tests():
    rng = Random(1870)
    stats = [0] * 4
    for n in range(7):
        for _ in range(30):
            C = [
                tuple(
                    rng.choice((-1, 1)) * rng.randint(1, n)
                    for _ in range(rng.randrange(4 if n else 1))
                )
                for j in range(rng.randrange(9))
            ]
            real = any(binary.verifies(C, s) for s in product(range(2), repeat=n))
            for solve in [solve2, solve3]:
                A = Calls(n, C)
                _, ok, cuts = A.test(n, C, solve, full=n <= 2 and A.t <= 8)
                assert not cuts or real
                stats[int(real) * 2 + int(ok)] += 1
    print("signed probes on arbitrary sources", stats)


def check_prefix(n, C, receiver, solve):
    good = [s for s in product(range(2), repeat=n) if binary.verifies(C, s)]
    assert good and {s[:2] for s in good} == {(1, 0)}
    trace = [read(receiver.H, u, receiver.run(u), solve) for u in range(3)]
    D = receiver.D
    assert trace == [(0, D, 0, 1), (0, D + 1, 1, 0), (1, D + 1, 0, 1)]
    # Real solutions with these two primary bits always admit all
    # buffer settings before the bans. Over the first three commands
    # the live projection is determined by just these four sites.
    x = {0: 1, 1: 0}
    counts = []
    for k in range(4):
        num = 0
        for x[D], x[D + 1] in product(range(2), repeat=2):
            num += all((x[i], x[j]) != (u, v) for i, j, u, v in trace[:k])
        counts.append(num)
    assert counts == [4, 4, 2, 0]
    return trace


def controls():
    E = odd.cyclic(8)
    E += [E[0]]
    for w, dead in [
        ((1, 0) + (1,) * 6, False),
        ((1, 0, 1, 1, 0, 1, 1, 1), False),
        ((1, 0) + (1,) * 6, True),
    ]:
        q = list(odd.syndrome(E, w))
        q[-1] ^= dead
        C = odd.encode(E, q)
        T = Calls(8, C)
        trials = []
        for solve in [solve2, solve3, solve32]:
            _Y, ok, cuts = T.test(8, C, solve)
            if cuts:
                assert {x[:8] for x in cuts} == {w}
            trials.append((solve.__name__, ok, len(cuts)))
            if dead:
                assert not ok and not cuts
            elif solve == solve3 and w[4]:
                assert not ok and not cuts
                print("first loss", check_prefix(8, C, T, solve))
            else:
                assert ok and cuts
        print("eight", T.H, dead, q, trials, T.samples, T.queries)
    # Same issue on a seven-variable source. Reversing a name
    # preserves the promise and the moment closure at degree two.
    for drop in [-1, 0, 1]:
        n = 7
        C = binary.plane(drop, names=[1, -2, 3, 4, 5, 6, 7])
        T = Calls(n, C)
        _, ok, cuts = T.test(n, C, solve22)
        assert ok and cuts
        print("plane", drop, T.H, T.samples, T.queries, len(cuts))


if __name__ == "__main__":
    controls()
    random_tests()
