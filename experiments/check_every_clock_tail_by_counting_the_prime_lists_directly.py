"""Direct Hall counts and full-list comparisons on a finite fair tape."""
from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations, product

from coupled_demand_multipliers_with_correct_prime_laws import Arm, Coupling
from linear_support_by_two_recovered_evaluation_spaces import Layer, units
from pairing_every_fair_tape_of_two_punctured_prime_lists import EveryTape


@lru_cache(None)
def digits(q, s):
    return tuple(tuple((v//(q**i)) % q for i in range(s)) for v in range(1, q**s))


def hall(s, banned):
    X = digits(3, s)
    Y = digits(5, s)
    n, m = len(X), len(Y)
    adj = [sum((1 << j) for j, y in enumerate(Y) if not any(
        x[a] == u and y[b] == v for a, b, u, v in banned)) for x in X]
    unions = [0]
    for x in adj:
        unions.extend([r | x for r in unions])
    slacks = [n*u.bit_count()-m*i.bit_count() for i, u in enumerate(unions)]
    assert slacks[0] == slacks[-1] == 0 and min(slacks) >= 0
    return min(slacks[1:-1])


def boards():
    for s in (1, 2):
        worst = Counter()
        for t in range(s+1):
            for I in combinations(range(s), t):
                for J in permutations(range(s), t):
                    for c in product(range(15), repeat=t):
                        e = [(a, b, *divmod(v, 5)) for a, b, v in zip(I, J, c)]
                        worst[hall(s, e)] += 1
        assert worst == ({2: 8, 4: 8} if s == 1 else {24: 511})
        print(s, worst, sum(worst.values())*(2**(3**s-1)-2))


def fixture(D=2, d=1):
    u = units(3)
    a = Arm(Layer(3, D, (u[2], u[0]), d+1), (0, 1, 1), (0, 1))
    b = Arm(Layer(5, D, (u[1], u[2]), d+1), (1, 0, 2), (1, 4))
    return Coupling(d, a, b)


def raw(v, swap=False):
    # zero-based scalar codes for original nonzero digits
    if swap:
        return (v//24 % 8, v//4608 % 8), (v % 24, v//192 % 24)
    return (v % 8, v//192 % 8), (v//8 % 24, v//1536 % 24)


def code(q, x):
    return x[0]+q*x[1]-1


def encoded(pair):
    return tuple(tuple(code(q, x) for x in p) for q, p in zip((3, 5), pair))


def mult(q, u, v):
    # t^2 = -1 or -1-t
    (a, b), (c, d) = u, v
    return ((a*c-b*d) % q, (a*d+b*c-int(q == 5)*b*d) % q)


@lru_cache(None)
def word(q, c):
    x, y = (digits(q, 2)[i] for i in c)
    z = (0, 1) if q == 3 else (1, 4)
    factor, = (h for h in digits(q, 2) if mult(q, x, h) == z)
    a, b = mult(q, factor, y)
    return (b, 1, (1+a) % 3) if q == 3 else (1, a, (2+b) % 5)


def score(pair):
    x, y = pair
    a, b = word(3, x), word(5, y)
    return int(all(u or v for u, v in zip(a, b))), int(all(a)), int(all(b))


def census(xs):
    A, B, C = Counter(), Counter(), Counter()
    for (x, y), w in xs.items():
        A[x] += w
        B[y] += w
        C[score((x, y))] += w
    return A, B, [sum(w*pat[j] for pat, w in C.items()) for j in range(3)]


def difference(a, b):
    return [sum((u-v).values()) for u, v in zip(a[:2], b[:2])]


def with_source(hist):
    three, five = Counter(), Counter()
    for (x, y), w in hist.items():
        three[x, y[0]] += w
        five[x[0], y] += w
    return three, five


def original():
    law = fixture()
    bits = 22
    m = law.size
    cycles, tail = divmod(1 << bits, m)
    assert law.banned == ((0, 1, 2, 3),)
    paired = []
    for t in range(m):
        assert raw(t, True) == encoded(law.independent(t))
        x = encoded(law.bounded(t, bits))
        assert score(x)[0]
        paired.append(x)
    for i in range(tail):
        assert raw(i, True) == encoded(law.bounded(cycles*m+i, bits))
    for swap in (False, True):
        p = Counter(raw(i, swap) for i in range(m))
        assert len(p) == m
        complete = Counter(paired)
        for k in p:
            p[k] *= cycles
        for k in complete:
            complete[k] *= cycles
        wrong = complete.copy()
        for i in range(tail):
            p[raw(i, swap)] += 1
            complete[raw(i, swap)] += 1
            wrong[raw(i, not swap)] += 1
        a, b, c = map(census, (p, complete, wrong))
        assert a[:2] == b[:2] and difference(a, c) == [5888, 5888]
        assert (a[2][0], b[2][0]) == (3866623 + int(swap), 4192063 + int(swap))
        assert with_source(p) == with_source(complete)
        print("original", swap, cycles, tail, a[2], b[2], difference(a, c))
        repaired(law, swap, a, with_source(p))


def repaired(law, swap, baseline, grouped):
    p = EveryTape(law, five_fast=swap)
    assert (p.k, p.per, p.bits) == (24, 4608, 22)
    # Exhaust both finite period functions; cache them only on this miniature.
    whole = [p.period(i) for i in range(p.m)]
    old = [p.original(i) for i in range(p.tail)]
    assert all(encoded(pair) == raw(i, swap) for i, pair in enumerate(old))
    assert all((pair[0][0], pair[1][0]) == p.raw_pair(i % p.r) for i, pair in enumerate(whole))
    safe = [i for i in range(p.m) if i//p.r < p.k]
    assert all(score(encoded(whole[i])) == (1, 1, 1) for i in safe)
    donors = [k*p.m+i for k in range((p.tail+p.per-1)//p.per) for i in safe][:p.tail]
    assert len(set(donors)) == p.tail
    trans = {}
    for i, v in enumerate(donors):
        assert p.donor(i) == v and v % p.r == i % p.r
        trans[v] = p.cut+i
        trans[p.cut+i] = v
    p.before = lambda t: whole[t % p.m] if t < p.cut else old[t-p.cut]
    hist = Counter()
    for t in range(1 << p.bits):
        assert p.partner(t) == trans.get(t, t)
        hist[p.sample(t)] += 1
    final = Counter({encoded(pair): weight for pair, weight in hist.items()})
    assert with_source(final) == grouped
    actual = census(final)
    assert actual[:2] == baseline[:2] and actual[2][1:] == baseline[2][1:]
    assert actual[2][0] == 1 << p.bits
    print("all tapes", swap, "reserve", p.k, "donors per cycle", p.per, "covers", actual[2], flush=True)


def changing():
    law = fixture(6, 2)
    # Source values 1,-1 interpolate to 1-2t, zero at t=2 or 3.
    p = EveryTape(law)
    a, b = law.arms
    assert p.bits == 64
    ix = 0
    for j in range(2):
        x, y = (code(q, tuple((-1)**j*z % q for z in arm.z)) for q, arm in zip((3, 5), (a, b)))
        ix += (24*x+y)*(p.r**j)
    tapes = (p.cut+ix, p.donor(ix), ix, p.cut-1, p.cut, p.cut+p.tail-1, p.donor(p.tail-1))
    changed = [0, 0]
    for t in tapes:
        assert p.partner(p.partner(t)) == t
        output = p.sample(t)
        pads = []
        for j, (arm, xs) in enumerate(zip(law.arms, output)):
            q = arm.upper.q
            f, c = arm.extend(xs[:2])
            if any(c):
                changed[j] += 1
            seq = [mult(q, x, v) for x, v in zip(xs, f)]
            assert seq[:2] == [arm.z]*2 and all(map(any, f))
            if t in (ix, p.cut+ix, p.donor(ix)):
                assert any(c)
            values = [(v, 1, (1+u) % 3) if q == 3 else (1, u, (2+v) % 5) for u, v in seq]
            pads.append([w for row in values[2:] for w in row])
        assert all(x or y for x, y in zip(*pads))
    print("changing", p.bits, "tail", p.tail, "first selected donor",
          p.donor(ix), "nonzero corrections", changed)


if __name__ == '__main__':
    boards()
    changing()
    original()
