"""Rational directional compression during repeated dense sign phases.

Every calculation controlling the sampler and verifying errors is rational.
The full-state vectors in the small tests are independent references only.
"""
from fractions import Fraction as F
from math import isqrt
import sys

from sampling_a_dense_score_on_an_already_correlated_state import (
    State, Diagram, isolated, fwht, trace, mul, add, neg, transpose as tr,
    rank, inverse, score, verifier,
)


def scaled(a, z):
    return [[z*x for x in row] for row in a]


def unit(n):
    return [[F(i == j) for j in range(n)] for i in range(n)]


def mesh(scale):
    """A power of two at least scale, for specifying a rounding grid."""
    return 1 << max(1, (scale.numerator//scale.denominator).bit_length())


def dot(v, w):
    return sum(x*y for x, y in zip(v, w))


def act(a, v):
    return [dot(row, v) for row in a]


def rounded(v, square, k):
    """Round v/sqrt(square) toward zero to denominator k."""
    out = []
    for x in v:
        t = (k*x)**2 / F(square)
        h = isqrt(t.numerator//t.denominator)
        out.append(F(h if x >= 0 else -h, k))
    return out


def span(g, c, tau, stats, force=False):
    """Physical block is W T Y, with g=W*W and c=T Y Y* T*.

    Return columns a in the coordinates of W and left inverse h, so W a h
    is the projection of W into span(W a). g need not be the identity.
    """
    d = len(g)
    tol = tau**2
    grid = mesh(1024*d*d/tol)
    assert all(sum(abs(z-(i == j)) for j, z in enumerate(row)) <= F(1, 2)
               for i, row in enumerate(g))
    assert trace(g, c) <= 4
    cols = []
    residual, h = unit(d), []
    while True:
        s = mul(mul(residual, c), tr(residual))
        m = mul(s, g)
        mass = trace(s, g)
        assert mass >= 0
        if mass <= tol:
            break
        trials = tr(m)
        steps = (16*d).bit_length()
        for j in range(1, steps+1):
            if j == steps or not force:
                best = None
                for v in trials:
                    z = dot(v, act(g, v))
                    if z > 0:
                        val = dot(v, act(g, act(m, v)))/z
                        if best is None or val > best[0]:
                            best = val, z, v
                val, z, v = best
                if val >= tol/4 or j == steps:
                    break
            trials = [act(m, v) for v in trials]
        stats["power"] = max(stats["power"], j)
        if val < tol/4:
            break
        cols.append(rounded(v, z, grid))
        a = tr(cols)
        ag = mul(cols, g)
        gram = mul(ag, a)
        assert all(sum(abs(x-(i == j)) for j, x in enumerate(row)) < F(1, 2)
                   for i, row in enumerate(gram))
        h = mul(inverse(gram), ag)
        assert mul(h, a) == unit(len(cols))
        residual = add(unit(d), neg(mul(a, h)))
        new = trace(mul(mul(residual, c), tr(residual)), g)
        assert mass-new >= tol/8
        assert len(cols) <= d and len(cols)*tol <= 32
    if not cols:
        raise ArithmeticError("zero state")
    # Direct count of nonzero directions removed, for these small tests.
    stats["discarded"] += rank(c)-len(cols)
    stats["lost"] += mass
    return tr(cols), h


def sweep(state, tau, delta, stats):
    """Prefix projections leave later suffix cores completely unchanged."""
    carry, env, out = [[F(1)]], [[F(1)]], []
    for j, pair in enumerate(state.pairs[:-1]):
        t = mul(carry, pair[0])+mul(carry, pair[1])
        c = mul(mul(t, state.r[j+1]), tr(t))
        b = len(env)
        g = [r+[0]*b for r in env]+[[0]*b+r for r in env]
        a, h = span(g, c, tau, stats)
        out.append((a[:b], a[b:]))
        env = mul(mul(tr(a), g), a)
        carry = mul(h, t)
    k = mesh(8*len(env)/delta)
    out.append(tuple([rounded(r, 1, k) for r in mul(carry, last)]
                     for last in state.pairs[-1]))
    y = State(out)
    assert F(1, 4) <= y.norm <= 4
    stats["bond"] = max(stats["bond"], y.bond)
    return y


def crossing():
    for n in [1,1000]:
        x = (n,1,0)
        y = (n,F(20,29),F(21,29))
        z = (n,0,F(21,29))
        w = tuple(max(0,a-F(1,100)) for a in y)
        def e(v):
            return sum((F(a)-b)**2 for a,b in zip(x,v))/(n*n+1)
        assert e(z)/e(y) == F(641,261) and e(w)<e(y)
    # Near-equal singular pair, one genuine small direction, a non-axis basis.
    c = [[F(1, 2), F(1, 2), 0], [F(1, 2), F(1, 2), 0], [0, 0, F(1)]]
    c[0][0] += F(1, 10**9)
    stats = dict(power=0, lost=0, discarded=0)
    a, h = span(unit(3), c, F(1, 100), stats, force=True)
    assert len(h) == 2 and stats["discarded"] == 1 and stats["power"] == 6
    assert 0 < stats["lost"] < F(1, 10**8)
    print("crossing", F(641,261), "true powers", stats["power"], "lost", float(stats["lost"]))

def flip(f):
    # An exact common-panel shortcut, verified solely from printed fields
    # and the expanded pairs. The target already follows from the fields.
    n = f.n
    y = sum((x > 0) << i for i, x in enumerate(f.b))
    actual = isolated(n, y)
    assert (f.h, f.b, f.c, f.zero) == (actual.h, actual.b, actual.c, actual.zero)
    d = Diagram(n, f, ((y >> j << j,) for j in range(1, n+1)))
    assert max(d.widths) == 2
    return d


def input_state(n, delta):
    # Flat amplitudes plus delta on all ones, then one global rescaling.
    assert n % 2 == 0
    b = F(1, 1 << (n//2))
    core = ([[1,0],[0,0]], [[1,0],[0,1]])
    pairs = [([[b,0]], [[b,delta]])]+[core]*(n-2)+[([[1],[0]], [[1],[1]])]
    return State(pairs)


def scale(state, ratio):
    return State([tuple(scaled(a, ratio) for a in state.pairs[0])]+state.pairs[1:])


def repeat(files, m, perturb):
    n = 12
    alpha = F(1, 256*m*n)
    tau = alpha/2
    s = input_state(n, perturb)
    truth = [s.amplitude(i) for i in range(1 << n)]
    assert dot(truth, truth) == s.norm and 2*perturb < alpha
    s = scale(s, rounded([F(1)], s.norm, mesh(8/alpha))[0])
    d = [flip(isolated(n, y)) for y in (1, 0)]
    stats = dict(lost=0, discarded=0, power=0, bond=0)
    for i in range(m):
        x = s.phase(d[i%2]).hadamard(n)
        x = scale(x, F(1, 64))
        assert x.norm == s.norm
        s = sweep(x, tau, alpha, stats)
        truth[1-i%2] *= -1
        truth = fwht(truth)
    total = dot(truth, truth)
    exact = {i: z*z/total for i, z in enumerate(truth)}
    law = s.distribution(0, [[1]])
    tv = sum(abs(law.get(i, 0)-p) for i,p in exact.items())/2
    assert tv < F(1, 10000)
    hit, approx = score(exact, files), score(law, files)
    assert all(abs(x-y) <= tv for x,y in zip(hit, approx))
    assert hit[0] > F(1, 10) and hit[2] == approx[2] == 0
    if perturb:
        assert stats["discarded"] > 0 and 0 < tv
    else:
        # Aggregated cheap comparator. One value at the known mark, one
        # elsewhere. A global minus in each two-phase step is immaterial.
        assert m % 2 == 0
        marked = ordinary = F(1, 64)
        for _ in range(m//2):
            twice_mean = (4095*ordinary-marked)/2048
            marked, ordinary = twice_mean+marked, twice_mean-ordinary
        assert exact == {i: (marked if i == 1 else ordinary)**2 for i in range(4096)}
    assert stats["bond"] == 2 and stats["power"] == 1
    assert tv < F(23,10**7)
    # A draw over dyadic ranks, checked against the exact measured law.
    items = sorted(law, key=lambda i: tuple(i >> j & 1 for j in range(n)))
    for i in range(16):
        u = F(2*i+1, 32)
        label = s.quantile(0, [[1]], u)
        left = sum(law[k] for k in items[:items.index(label)])
        assert left <= u < left+law[label]
    print("phases", m, "extra", perturb, "bond", stats["bond"],
          "directions dropped", stats["discarded"], "max power", stats["power"],
          "TV", float(tv), "actual", list(map(float, hit)),
          "estimated", list(map(float, approx)), flush=True)
    return truth


if __name__ == "__main__":
    crossing()
    files = verifier("--physical" in sys.argv)
    baseline = repeat(files, 24, F(0))
    assert len(set(baseline)) == 2
    repeat(files, 24, F(1, 2**22))
