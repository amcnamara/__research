"""Literal gain certificates and uniform microscopic bounds for a false triple."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from random import Random

from interior_selector_marginal import A, W, bridge, mul, private
from native_loss_after_pin_reversal import trailing_rows


def row_loss(x, sites, t, s):
    first, v, w = sites
    word = (t, 1-x[first], s)
    guards = sum(word == (b, y, 1-(b & y)) for b, y in product(range(2), repeat=2))
    return guards + s*(1-x[v])*(1-x[w])


def controls(x, rows):
    allowed = []
    for row in rows:
        choices = []
        for t in (0, 1):
            losses = [row_loss(x, row, t, s) for s in (0, 1)]
            choices.extend((t, s) for s, z in enumerate(losses) if z == min(losses))
        allowed.append(choices)
    return allowed


def check_word(x, rows, gates, pins):
    n = len(x)
    failed = {j for j, r in enumerate(rows) if not any(x[i] for i in r)}
    union = {i for j in failed for i in rows[j]}
    old = [row_loss(x, r, *g) for r, g in zip(rows, gates)]
    gains = {}
    for i in union:
        after = list(x)
        after[i] = 1
        gains[i] = pins[i]-1 + sum(old[j]-row_loss(after, rows[j], *gates[j])
                                     for j in ((i-k) % n for k in range(3)))
    safe = {i for i in union if gains[i] <= 0}
    surplus = sum(max(0, g-1) for g in gains.values())
    budget = len(failed)-sum(gains.values())
    runs = 0 if len(union) == n else sum((i-1) % n not in union for i in union)
    assert len(union) == len(failed)+2*runs
    assert budget >= sum(not gates[j][0] for j in failed) + sum(not pins[i] for i in union)
    assert surplus+budget+2*runs <= 5*len(safe)
    interior = 0
    for k in range(0, n, 3):
        local = [(k+j) % n for j in (-1, 0, 1, 2)]
        if not set(local) <= failed:
            continue
        interior += 1
        b, c = k+1, k+2
        if pins[b] and pins[c] and all(gates[j][0] for j in local):
            prev, u, v, w = [gates[j][1] for j in local]
            assert gains[b] == 2-2*(u+v)+prev
            assert gains[c] == 1-2*w+u+v
            assert (gains[b], gains[c]) != (1, 1)
    assert len(failed) <= 3*interior+5*runs
    assert len(failed) <= 33*len(safe)
    return gains


def native_checks():
    total = 0
    for n in (3, 6):
        rows = trailing_rows(n)
        for x in product(range(2), repeat=n):
            choices = controls(x, rows)
            masks = list(product(range(2), repeat=n)) if n == 3 else [(1,)*n, (0, 1)*(n//2)]
            for gates in product(*choices):
                for pins in masks:
                    check_word(x, rows, gates, pins)
                    total += 1
    rng = Random(525913)
    for n in (9, 24, 48, 93):
        rows = trailing_rows(n)
        for _ in range(256):
            p = rng.random()
            x = tuple(int(rng.random() < p) for _ in rows)
            gates = tuple(rng.choice(opts) for opts in controls(x, rows))
            pins = [rng.randrange(2) for _ in rows]
            check_word(x, rows, gates, pins)
            total += 1
    n = 12
    zero = (0,)*n
    g = check_word(zero, trailing_rows(n), [(1, int(j % 3 == 0)) for j in range(n)], (1,)*n)
    assert [g[i] for i in range(n)] == [1, 0, 2]*(n//3)
    return total


def row_means():
    result = []
    for c in (0, 1):
        m = private(c)
        hist = Counter()
        for i, j in product(range(3), repeat=2):
            score = int(i == 0 and j != 0)-int(i == j and j != 0)
            hist[score] += m[i][j]
        result.append(F(sum(k*v for k, v in hist.items()), sum(hist.values())))
    assert result == [F(2-2*A, 3*(5*A+1)), F(-2*A-4, 5*W)]
    return result


def microscopic_checks():
    old_false, old_true = row_means()
    perturb = F(1, 32*W)
    assert (old_false-old_true)/2-perturb > F(1, 2000)
    assert -(old_false+old_true) < F(27, 100)
    # A negative native change of at most two rows at a tied selector.
    assert F(1, 2000)-F(27, 100*4*512) > F(1, 3000)
    assert 2*((F(A+1, A))**2-1) < F(1, 50)
    assert (F(27, 10))**31 > 24*2*10**9
    assert (F(27, 10))**31 > 24*16000
    assert F(10**9, 2*4000**2) > 30
    assert (1-F(1, 2500))**2*F(A, A+1)**4*F(17, 15) > F(11, 10)
    assert F(27, 10)**8 > 2500
    assert 15/F(27, 10)**200 + 3*F(A, A+1)**(169000//20) < F(1, 100)
    assert 8*512*338000 > 10**9
    assert F(8*512*338000, 2*6000**2) > 18
    # Enumerate a clamped two-row swap with literal right and left colors.
    # Each bridge matrix here has a common scale of three.
    count = 0
    for k, outer, last, shift in product((2, 3), range(3), range(3), range(3)):
        left = bridge(k)
        right = bridge(k, shift)
        chain = lambda x, y: mul(mul(mul(mul(left, private(x)), left), private(y)), right)[outer][last]
        ratio = F(chain(0, 1), chain(1, 0))
        rho = F(W**k+2, W**k-1)
        assert 1/rho**3 <= ratio <= rho**3
        expectation = F(0)
        for u, v, z, w in product(range(3), repeat=4):
            rest = left[outer][u]*left[v][z]*right[w][last]
            old = private(1)[u][v]*private(0)[z][w]
            new = private(0)[u][v]*private(1)[z][w]
            expectation += F(rest*old**2, (old+new)*chain(1, 0))
        assert expectation >= 1/(1+ratio)
        count += 1
    return count


if __name__ == "__main__":
    print(f"{native_checks()} literal raw, gate, selector and pin configurations checked.")
    print(f"{microscopic_checks()} complete clamped two-row transition expectations.")
    print("A twelve-site all-zero example has gains (1,0,2) per period; all protected sites are ties.")
