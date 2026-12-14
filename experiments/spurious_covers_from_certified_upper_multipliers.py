"""An adversarial choice of upper-layer multipliers on a fixed false 3-CNF.

The large controls are exact dimensions and compressed old/block witness values.
The nine-block controls call the signed inclusion verifier on a smaller model.
"""

from dataclasses import dataclass
from itertools import product

from joint_cover_on_reindexed_demand_checks import basis
from linear_support_by_two_recovered_evaluation_spaces import Layer, certify, dot, units
from one_common_pair_of_checks_for_all_affine_marker_queries import affine_output
from one_pair_of_signed_demand_matrices_for_every_formula_size import Support, alphabet


@dataclass(frozen=True)
class Sizes:
    n: int
    d: int
    D: int
    m: int
    N: int
    highrows: int
    full: int
    partial: int


def growth(n):
    d = 14 * n + len(alphabet(n))
    if d < 66:
        raise ValueError("use an additional unused name")
    D = 256 * d
    m = 4000 * D.bit_length()
    N = D * m
    h = n + 1
    upper = 31 * N // 4000 - h
    s = 99 * m // 100
    K, r = divmod(upper, s)
    assert 2 * d <= K and 100 * K < D and K + 2 < 127 * d
    assert N // 500 + (D // 32) * (m // 125) + upper + h == N // 100
    assert (D // 32) * m * 262144 == 8192 * N
    assert d * m * 262144 == 1024 * N
    assert s > D.bit_length() + 1
    return Sizes(n, d, D, m, N, upper, K, r)


def witness(n, mark, query=0):
    """Both primes receive the constant kernel word 1. The binary CRT
    condition is checked even when turning off arbitrary input clauses."""
    f = alphabet(n)
    d = 14 * n + len(f)
    src = affine_output(n, f, (mark - 1,) * n, query, mark)
    old = [(a + 1) % 15 for a in src]
    assert all(old) and len(old) == d
    assert all((a + 10) % 15 for a in old[13 * n : d - n])
    assert old[d - n + query] == (1 if mark else 14)
    return old + [1, 1]


def compressed(n):
    """Retain one symbol per old coordinate, one per padding class.
    Only one added direction besides the original variables and pad scalar.
    These kernels lift into the true large identity draw by repetition."""
    f = alphabet(n)
    z = affine_output(n, f, (0,) * n)
    d = len(z)
    dirs = []
    for i in range(n):
        row = affine_output(n, f, tuple(int(i == j) for j in range(n)))
        dirs.append(tuple(a - b for a, b in zip(row, z, strict=True)) + (0, 0))
    checks = {}
    for q in (3, 5):
        small = dirs + [(0,) * d + (int(q == 5), int(q == 3)), (1,) * (d + 2)]
        checks[q] = basis(q, small, d + 2)
        assert len(checks[q]) == d - n
    return Support.from_checks(n, checks)


def repeated_proof(n):
    g = growth(n)
    h = compressed(n)
    s = h.input((1 << len(h.clauses)) - 1)
    for mark in (0, 1):
        for query in range(n):
            w = witness(n, mark, query)
            assert all(s.valid(w, query, mark, q) for q in (3, 5))
            hist = [0] * 15
            for a in w[: g.d]:
                hist[a] += g.m
            hist[w[g.d]] += g.m * 127 * g.d
            hist[w[g.d + 1]] += g.m * 128 * g.d
            assert sum(hist) == g.N and hist[0] == 0
            if query == 0:
                print(
                    "Rated",
                    mark,
                    g,
                    "support >=",
                    g.N // 262144 + 1,
                    "residues",
                    hist[1:],
                    flush=True,
                )


@dataclass
class Tiny:
    q: int
    A: tuple
    lower: Layer
    upper: Layer
    mult: tuple

    def interpolate(self, old):
        """Cancel arbitrary offsets on the first two blocks.
        Evaluation at 0 and 1 prescribes both constant and linear coefficients."""
        q = self.q

        def at(i):
            aim = (1 - old[i]) % q
            return next(
                x
                for x in product(range(q), repeat=4)
                if self.upper.mul(x, self.mult[i]) == (aim,) * 4
            )

        a = at(0)
        b = tuple((y - x) % q for x, y in zip(a, at(1), strict=True))
        u = (1 - old[0]) % q
        v = (old[0] - old[1]) % q
        alpha = tuple((x + y) % q for x, y in zip(a, b, strict=True))
        assert alpha == at(1)
        ret = []
        for i in range(9):
            r = self.upper.mul(self.upper.vector(i), b)
            sym = tuple((x + y) % q for x, y in zip(a, r, strict=True))
            m = self.lower.mul(self.lower.vector(i), (v, v))
            low = tuple((u + y) % q for y in m)
            local = (1 - old[i]) % q if i < 2 else 0
            ret += list(self.upper.mul(self.mult[i], sym)) + [local] + list(low)
        assert all(dot(r, ret) % q == 0 for r in self.A)
        ans = [(a + (old[j // 7] if j < 14 else 0)) % q for j, a in enumerate(ret)]
        assert ans[:14] == [1] * 14
        return ans

    def padding(self, old):
        """Use message one at the upper level and ones on the other slots."""
        word = [v for x in self.mult for v in x + (1, 1, 1)]
        assert all(word) and not any(dot(r, word) % self.q for r in self.A)
        return [(v + (old[j // 7] if j < 14 else 0)) % self.q for j, v in enumerate(word)]


def calibration(q, distinct):
    # A local split with four common zero positions. Both short spaces have
    # dual distance one here. Only the algebraic certificate is being tested.
    m = 7
    D = 9
    S = units(m)
    L = (S[4],)
    M = S[5:]
    H = S[:4]
    u = Layer(q, D, M, 3)
    v = Layer(q, D, H, 3)
    mult = tuple(product(range(1, q), repeat=4))[:D] if distinct else (v.vector(1),) * D
    assert len(set(mult)) == (D if distinct else 1)
    gen = [(0,) * (i * m) + L[0] + (0,) * ((D - 1 - i) * m) for i in range(D)]
    gen += u.generate([u.vector(1)] * D)
    gen += v.generate(mult)[:9]  # Two complete coefficients plus one row.
    pads = set([2, 3, 4, 5] if q == 5 else [6, 7, 8])
    gen.append(tuple(int(j in pads) for j in range(D) for _ in range(m)))
    A = basis(q, gen, D * m)
    assert len(A) == 38 and len(A) + len(gen) == D * m
    c = certify(q, A, D, L, M, H, 3, 2)
    assert c and c[0] == 3
    failed = sum(bool(sum(row) % q) for row in A)
    assert failed == ({3: 24, 5: 29}[q] if distinct else 0)
    print(
        "Scaled",
        q,
        "distinct" if distinct else "identity",
        "check bound",
        c[0],
        "ones losses",
        failed,
    )
    return Tiny(q, A, u, v, mult)


def small():
    for q in (3, 5):
        calibration(q, False)
    pair = {q: calibration(q, True) for q in (3, 5)}
    for q, p in ((3, 5), (5, 3)):
        before = after = 0
        for src in product(range(15), repeat=2):
            a = pair[q].padding(src)
            b = pair[p].interpolate(src)
            assert all(x or y for x, y in zip(a, b, strict=True))
            before += int(0 in src)
            after += 1
        assert (before, after) == (29, 225)
        print("Pads protected modulo", q, "old misses", before, "new covers", after)


if __name__ == "__main__":
    repeated_proof(4)
    repeated_proof(5)
    small()
