"""True views of a single program until the last requested trit.

L measured links display the ordinary sums of L pairs of Boolean guards.
Each individual guard enables one release in each of many copies. These
aliases are part of the matrix. All affine equations use coordinates Z, T
in that order. Charge only the rank on Z, plus the actual raw assignments.
"""

from itertools import product

from answering_small_public_views_of_the_matching_program import (
    Scopes,
    close_at,
    independent,
    pivots,
    solve3,
)
from lifting_arbitrary_partial_words_on_a_programmed_strip import Restrictions
from recovering_the_clause_matrix_of_a_single_ternary_strip import recover
from releasing_one_vertex_of_a_programmed_matching import candidates, digit, valid


def read_pairs(length, h, equations, want):
    """Complete partially specified pairs and target trits with some Z nonzero.

    Prescribing just one member of a pair can leave a two-element list.
    Branch only there. Solve the rest over F3. False here excludes a
    nonzero release, independently of what the source formula says.
    """
    bits = {i: b for i, b in want.items() if i < 2 * length}
    if any(b not in (0, 1) for b in bits.values()):
        return False
    target = {i - length: v for i, v in want.items() if i >= 2 * length}
    other = sorted({i ^ 1 for i in bits} - bits.keys())
    for y in product((0, 1), repeat=len(other)):
        expanded = bits | dict(zip(other, y, strict=True))
        keep = {i // 2: b + expanded[i + 1] for i, b in expanded.items() if not i % 2}
        rows = equations + close_at(keep | target)
        u = solve3(length + h, rows)
        if u is False:
            continue
        if not any(u[:length]):
            for i in range(length):
                if i not in keep:
                    q = solve3(length + h, rows + [({i: 1}, 1)])
                    if q is not False:
                        u = q
                        break
            else:
                continue
        a = [b for r in u[:length] for b in digit(r)]
        for i, b in expanded.items():
            a[i] = b
        assert any(a) and [a[i] + a[i + 1] for i in range(0, len(a), 2)] == u[:length]
        return a, u[length:]
    return False


class Paired:
    def __init__(self, model, length):
        M = self.M = model
        h = M.h
        self.length = length
        self.count = count = 2 * length
        assert 0 < count <= h
        self.extra = [(-b,) for _, b in M.digits[:h]]
        for i in range(count, h):
            a, c = M.digits[i][0], M.digits[i % count][0]
            self.extra.extend(((-a, c), (a, -c)))

    def matrix(self):
        M, count = self.M, self.count
        B, signs, sets, _ = M.matrix()
        n = B // 2
        tails = [{abs(x) - 1 + n * (x < 0) for x in C} for C in self.extra]
        m = len(M.cnf) + len(tails)
        controller = [M.digits[i][0] - 1 for i in range(count)]
        probes = [(m + controller[i], controller[i + 1]) for i in range(0, count, 2)]
        probes += [(m + a - 1, b - 1) for a, b in M.digits[M.h :]]
        return (
            B,
            [1] * len(tails) + signs,
            sets[: len(M.cnf)] + tails + sets[len(M.cnf) :],
            probes,
        )

    def whole(self, z, t):
        """Test a full trial. If Z is nonzero no SAT decision is needed."""
        M = self.M
        assert len(z) == self.length
        p = [b for v in z for b in digit(v)]
        x = [p[i % self.count] for i in range(M.h)]
        w = M.witness(x, t)
        if w:
            assert valid(w, self.extra)
        return w

    def prefix(self, observations, selector=None):
        M, L = self.M, self.length
        z = [observations.get(i, 1) for i in range(L)]
        if any(z):
            return self.whole(z, [observations.get(L + i, 0) for i in range(M.h)])
        fixed = dict.fromkeys(range(M.h), 0) | {
            M.h + i - L: v for i, v in observations.items() if i >= L
        }
        w = M.solve(fixed, selector)
        if w:
            assert valid(w, self.extra)
        return w

    def owners(self):
        M, count = self.M, self.count
        return {
            abs(x): i % count for i in range(M.h) for x in (*M.digits[i], *M.trits[i])
        }

    def earlier(self, pins, equations, stats=None, scopes=None):
        """pins on the Boolean circuit, before doubling into complementary rails."""
        M, count = self.M, self.count
        if pins.get(M.one, 1) != 1:
            return False
        A = scopes or Scopes(M)
        G, S, E, T = A.prepare(pins)
        equations = independent(self.length + M.h, equations)
        if equations is False:
            return False
        if len({i % count for i in G}) != count:
            return
        r = len(
            pivots(
                self.length,
                [
                    ({i: v for i, v in a.items() if i < self.length}, 0)
                    for a, _ in equations
                ],
            )
        )
        owners = self.owners()
        touched = {owners[j] for j in pins if j in owners}
        # If all guards had to be zero, changing a nonempty subset of the
        # undisplayed bits to one would preserve all affine answers.
        if len(touched) + 2 * r >= count:
            return

        def choose(want):
            fixed = {}
            for i, z in want.items():
                j = i % count if i < M.h else i - M.h + count
                if fixed.setdefault(j, z) != z:
                    return False
            choice = read_pairs(self.length, M.h, equations, fixed)
            if not choice:
                return False
            a, t = choice
            return [a[i % count] for i in range(M.h)] + t

        # A release bit is Boolean. Sum one has two encodings in the
        # parent circuit, of which the second one is forbidden here.
        zeros = {M.digits[i][1]: 0 for i in S}
        if any(pins.get(v, 0) for v in zeros):
            return False
        w = A.windows(pins | zeros, stats, G, S, E, T, choose)
        if w:
            assert valid(w, self.extra)
        return w


def identify(P):
    for M, extra in candidates(P):
        r = 3 * M.h - extra
        if r % 4 or not 0 < r <= 2 * M.h:
            continue
        A = Paired(M, r // 4)
        b, signs, scopes, probes = A.matrix()
        if (b, signs, scopes) != (P.B, P.signs, P.rows):
            continue
        keys = {(a - len(M.cnf) - extra, b): i for i, (a, b) in enumerate(probes)}
        observed = {}
        for a, b, v in P.observed:
            i = keys.get((a, b))
            if i is None or i in observed:
                return
            observed[i] = v
        return A, observed


def read(D, raw_bits=None, linear=(), *, selector=None):
    """Return an original word, False on certified failure, None outside.

    Additional queries use the preactivation procedure. Otherwise answer
    the recovered matching directly, including the binary continuation.
    """
    R = recover(D)
    if R is None:
        return
    data = identify(R.program)
    if not data:
        return
    A, observed = data
    M = A.M

    def rails(w):
        u = [w[j] for j in range(1, M.B + 1)]
        return u + [1 - v for v in u]

    if not raw_bits and not linear:
        w = A.prefix(observed, selector)
        return R.lift(rails(w)) if w else w
    Q = Restrictions(R, raw_bits or {})
    scopes = Scopes(M)
    rows = list(linear) + close_at(observed)

    def solve(pins):
        required = {}
        for i, b in pins.items():
            j = i % M.B + 1
            v = b ^ int(i >= M.B)
            if required.setdefault(j, v) != v:
                return False
        w = A.earlier(required, rows, scopes=scopes)
        return rails(w) if w else w

    return Q.answer(solve)
