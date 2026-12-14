"""Exact small path sums and growing, controlled two-pass blocks.

--physical repeats all literal comparisons for each six-bit terminal word.
"""
from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import product
import sys

from controlled_sweeps_across_mounted_copy_cycles import CASES, bad, source, words
from sampling_a_prefix_through_shared_coherent_memory import original_scores
from reversing_a_second_sweep_on_a_mounted_witness import rotate


def bells(m, linked):
    """The complete Bell gadget is a signed permutation for each context."""
    def context(p, t):
        if not linked:
            return 0, 0
        return sum(p) % 2 ^ (sum(t) >= 2), sum(t) % 2 ^ (sum(p) >= 2)

    def run(x):
        y = ()
        for j in range(m):
            a, b = x[2*j:2*j+2]
            d, g = context(y, x[2*j+2:])
            paths = Counter()
            for t, r, c in words(3):
                u = (t ^ r ^ d, c)
                paths[u, t, r ^ b ^ t] += (-1)**(a*t+(b ^ t)*(c ^ g))
            for u in words(2):
                # Omitted sqrt(2) factors from two H gates and the uniform guess.
                assert sum(paths[u, l, 0] for l in range(2)) == 2*(-1)**(a*b)*(u == (b ^ d, a ^ g))
                assert sum(paths[u, l, r]**2 for l, r in words(2)) == 2
            y += (b ^ d, a ^ g)
        return y
    table = {x: run(x) for x in words(2*m)}
    assert len(set(table.values())) == 4**m
    print("Bell", m, linked, "all projections", F(1, 4**m), "one inner bit", F(1, 2))
    return table


MEM = tuple(words(2))
SCALAR = ((),)


def nonflat(rows, cuts=(0, 1, 4, 6)):
    """Evaluate every split adjoint row, effect and second moment independently."""
    n = cuts[-1]
    blocks = list(zip(cuts, cuts[1:]))
    initial = {x: (-1)**(len(bad(rows, x)) % 3 == 2) for x in words(n)}

    @cache
    def gate(p, t, a, b, first):
        return rotate(len(bad(rows, p+(0,)+t)), a, b, first)

    # Forward reference never stores the auxiliary registers.
    state = initial
    for lo, hi in blocks:
        for first in (True, False):
            for j in range(lo, hi):
                nxt = Counter()
                for x, w in state.items():
                    l = sum(x[lo:j]) % 2
                    r = sum(x[j+1:hi]) % 2
                    p = x[:lo]+(l,)*(j-lo) if first else x[:j]
                    t = x[j+1:] if first else (r,)*(hi-j-1)+x[hi:]
                    for c in range(2):
                        nxt[x[:j]+(c,)+x[j+1:]] += w*gate(p, t, x[j], c, first)
                state = nxt
    norm = 2**n * 65**(2*n)
    assert sum(v*v for v in state.values()) == norm

    # Enumerate the law of each conditional row draw; a rejected complete block
    # retries only this block, retaining the later old bits.
    @cache
    def back(z, tail, lo, hi, start):
        k = len(z)
        assert lo < k <= hi and k+len(tail) == n
        full = (k == hi)
        assert (start == ()) == full
        v = {(l, r): int(r == 0 if full else (l, r) == start) for l, r in MEM}
        def visit(pref, suffix, v):
            j = len(pref)-1
            if j < lo:
                if full:
                    a = v[0, 0]+v[0, 1]
                    assert a*a <= 2*sum(w*w for w in v.values())
                    yield (suffix, ()), a
                else:
                    for i, w in v.items():
                        yield (suffix, i), w
                return
            w = Counter()
            for b, l, r, u in words(4):
                p = pref[:lo]+(l,)*(j-lo)
                t = (r ^ u,)*(hi-j-1)+suffix[hi-j-1:]
                w[b, l, r] += (v[l ^ u, r ^ u] * gate(p, suffix, b, u, True)
                               * gate(pref[:j], t, u, pref[j], False))
            assert sum(a*a for a in w.values()) == 65**2 * sum(a*a for a in v.values())
            for b in (0, 1):
                yield from visit(pref[:j], (b,)+suffix, {i: w[b, *i] for i in MEM})
        out = dict(visit(z, tail, v))
        # A full block accepts 1/4: sqrt(2) from each boundary vector.
        assert sum(w*w for w in out.values()) == 65**(2*(k-lo))
        return out

    @cache
    def row(z, tail, start):
        k = len(z)
        if not k:
            return {(tail, ()): 1}
        lo, hi = next((a, b) for a, b in blocks if a < k <= b)
        result = {}
        for (s, mem), w in back(z, tail, lo, hi, start).items():
            for (x, _), u in row(z[:lo], s, ()).items():
                assert (x, mem) not in result
                result[x, mem] = w*u
        assert sum(a*a for a in result.values()) == 65**(2*k)
        return result

    maxima = []
    for k in range(1, n+1):
        mem = SCALAR if k in cuts else MEM
        D = len(mem)
        r0 = 1 if D == 1 else 2
        den = 2**n*r0*65**(2*k)
        max2 = total = 0
        for z in words(k):
            mass = 0
            mean = variance2 = 0
            for s in words(n-k):
                a = [row(z, s, m) for m in mem]
                old = {i: initial[i[0]] for i in a[0] if not i[1] or i[1][0] == 0}
                mass += sum(sum(v[i]*w for i, w in old.items())**2 for v in a)
                p = {i: sum(v[i]**2 for v in a) for i in a[0]}
                assert sum(p.values()) == D*65**(2*k)
                # Outside the initial support the symmetric score is zero.
                for i, j in product(old, repeat=2):
                    t = sum(v[i]*v[j] for v in a)*old[i]*old[j]
                    q = p[i]+p[j]
                    if q:
                        mean += t
                        variance2 += F(2*D*t*t, q)
            assert mean == mass and variance2 <= D*den
            prob = F(mass, den)
            truth = F(sum(a*a for y, a in state.items() if y[:k] == z), norm)
            assert D*prob >= truth
            if D == 1:
                assert prob == truth
            total += prob
            max2 = max(max2, variance2/den)
        assert total == 1
        maxima.append(round(float(max2), 6))
    print("split rows", row.cache_info().currsize, "local rows", back.cache_info().currsize,
          "second moment maxima by depth", maxima)
    return {x: F(a*a, norm) for x, a in state.items()}

def relabel(p):
    return int(bool(p) and p[0] and not p[-1])


def discrepancy(q):
    y = ()
    for c in q:
        y += (c ^ relabel(y),)
    return y


def envelope(m, h):
    """Reduced exact integer contraction. Equal shore labels are a direct sampler."""
    observed = {discrepancy(tuple((a, b)[j % 2] for j in range(m))) for a, b in words(2)}
    assert len(observed) == 4 and (0,)*m in observed and (1,)*m in observed
    passive = (F(1, 4), F(1+F(1, 2**(m*h)), 4), 0)
    ignored = tuple(v*F(4, 2**m) for v in passive)
    if m <= 12:
        state = dict.fromkeys(words(m), 1)
        fair = dict.fromkeys(words(m), 1)
        for j in range(m):
            nxt, flat = Counter(), Counter()
            for c in state:
                d = relabel(c[:j])
                g = sum(c[j+1::2]) % 2
                for b in range(2):
                    y = c[:j]+(b,)+c[j+1:]
                    nxt[y] += state[c]*(-1)**(c[j]*(d+g+b))
                    flat[y] += fair[c]
            state, fair = nxt, flat
        assert all(v*v == 4**(m-1)*(y in observed) for y, v in state.items())
        assert all(v == 2**m for v in fair.values())
        if m >= 3:
            assert any(relabel(y[:j]) for y in observed for j in range(m))
    print(m, "groups, data width", h, "one, both, none", [float(v) for v in passive],
          "all auxiliary or dephased", [float(v) for v in ignored])
    return passive, ignored


def exact_blocks(m, h):
    """Every data site, both passes. Common denominators, even h."""
    assert h % 2 == 0
    w = h+1
    n = w*m
    initial = {}
    for x in words(n):
        ok = all(x[j] or not any(x[j+1:j+w]) for j in range(0, n, w))
        initial[x] = 2**((m-sum(x[::w]))*(h//2)) if ok else 0
    den = 2**(m*(h+1))
    assert sum(a*a for a in initial.values()) == den

    def evolve(positions):
        # Extra labels record the selected control bits after each first sweep.
        state = {(x, ()): a for x, a in initial.items() if a}
        for j in range(0, n, w):
            middle = Counter()
            for (x, tags), a in state.items():
                g = sum(x[j+w::2*w]) % 2
                z = x[j+1:j+w]
                for t in words(h):
                    if not x[j] and z != t:
                        continue
                    sign = x[j]*(g+sum(u*v for u, v in zip(z, t)))
                    y = x[:j+1]+t+x[j+w:]
                    middle[y, tags+(x[j],)*(j//w in positions)] += (
                        a*(-1)**sign * (1 if x[j] else 2**(h//2)))
            assert all(not any(x[j+1:j+w]) for (x, _), a in middle.items() if a)
            state = Counter()
            for (x, tags), a in middle.items():
                if not a:
                    continue
                d = relabel(x[:j:w])
                for b in range(2):
                    for u in words(h):
                        if not b and any(u):
                            continue
                        y = x[:j]+(b,)+u+x[j+w:]
                        state[y, tags] += a*(-1)**(x[j]*(b+d))*(1 if b else 2**(h//2))
        total = Counter()
        for (x, _), v in state.items():
            total[x] += v*v
        common = den*2**(m*(2*h+1))
        assert sum(total.values()) == common
        return {x: F(total[x], common) for x in words(n)}

    actual = evolve(set())
    flat = evolve(set(range(m)))
    marked = {discrepancy(tuple((a, b)[j % 2] for j in range(m))) for a, b in words(2)}
    for x in actual:
        taps = x[::w]
        possible = all(x[j] or not any(x[j+1:j+w]) for j in range(0, n, w))
        cond = F(possible, 2**(h*sum(taps)))
        assert actual[x] == cond*F(taps in marked, 4)
        assert flat[x] == cond*F(1, 2**m)
    for j in range(m):
        one = evolve({j})
        assert all(2*one[x] >= actual[x] for x in actual)
        # An isolated opposite-shore control can absorb a single erased phase.
        assert one[(0,)*n] == (F(1, 8) if m >= 4 else F(1, 4))
    print("all measured words", n, "zero", actual[(0,)*n], flat[(0,)*n], "one", actual[(1,)*n])
    return actual, flat


def signed18():
    """A strict separation on the original 18-bit formulas before printing."""
    m, h = 6, 2
    n = m*(h+1)
    expected, ignored = envelope(m, h)
    gauge = tuple(int(i % 3 == 0) ^ (i % 2) for i in range(n))
    marked = {discrepancy(tuple((a, b)[j % 2] for j in range(m))) for a, b in words(2)}
    for i, mode in enumerate(CASES):
        rows = source(n//2, mode)
        clean = flat = count = 0
        for x in words(n):
            if any(all(x[v-1] != b for v, b in clause) for clause in rows):
                continue
            count += 1
            y = tuple(a ^ b for a, b in zip(x, gauge))
            assert len(set(y)) == 1 and y[::3] in marked
            clean += F(1, 4*2**(h*sum(y[::3])))
            flat += F(1, 2**(m+h*sum(y[::3])))
        assert (clean, flat) == (expected[i], ignored[i])
        print(n, mode, count, "source success", clean, flat)


def main(physical):
    for m in (1, 3, 5):
        assert (bells(m, False) == bells(m, True)) == (m == 1)
    for m, h in ((2, 2), (4, 2), (6, 4), (10, 16), (50, 50)):
        envelope(m, h)
    exact_blocks(4, 2)
    actual, flat = exact_blocks(2, 2)
    signed18()
    gauge = tuple(int(i % 3 == 0) ^ (i % 2) for i in range(6))
    def original(x):
        return tuple(a ^ b for a, b in zip(x, gauge))
    assert original((0,)*6) == (1, 1, 0, 0, 0, 1)
    expected, ignored = envelope(2, 2)
    for k, mode in enumerate(CASES):
        rows = source(3, mode)
        costs = original_scores(rows, mode, 6) if physical else {x: len(bad(rows, x)) for x in words(6)}
        nonuniform = nonflat(rows)
        clean, fair = [sum(law[x] for x in law if not costs[original(x)]) for law in (actual, flat)]
        assert (clean, fair) == (expected[k], ignored[k])
        other = sum(v for x, v in nonuniform.items() if not costs[x])
        print(mode, "grown blocks", clean, fair, "nonflat", float(other), flush=True)


if __name__ == "__main__":
    main("--physical" in sys.argv)
