"""A reversible failed-clause phase between two public-address evaluations.

The dense and sparse classical evaluations below use exact amplitudes. States
use bit w (LSB variable one), with label 1+2*w. Neither scorer takes a target.
The only witness arguments occur in tests of the score or of direct search.
"""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product

from check_single_phase_chain_readout import transform
from near_uniform_protected_syndromes_by_affine_sampling import Field


def power(field, x, d):
    y = 1
    while d:
        if d & 1:
            y = field.mul(y, x)
        d >>= 1
        x = field.mul(x, x)
    return y


@lru_cache(4096)
def mask(field, n, step, point, h, weight):
    """A packed binary affine form. The low bit is its constant term."""
    value = field.mul(power(field, point, step-1), weight)
    scale = power(field, point, step)
    out = 0
    for j in range(n+1):
        out |= ((value & h).bit_count() & 1) << j
        value = field.mul(value, scale)
    return out


def slots(field, n, d, m, step, address):
    """Rows (point origin, form origin, point slope, form slope).
    Last row (point origin, point slope, common hash argument, final form).
    """
    if len(address) != 4*d or not all(0 <= x < field.q for x in address):
        raise ValueError("ordinary field address required")
    if not (0 < m <= field.q and step >= m):
        raise ValueError("invalid slot count or padding")
    rows = [address[4*j:4*j+4] for j in range(d-1)]
    z, t, xi, u = address[-4:]
    ans = []
    for s, weight in enumerate(field.powers(xi, m)):
        first = tuple(mask(field, n, step, a ^ field.mul(s, b),
                           h ^ field.mul(s, k), 1) for a, h, b, k in rows)
        ans.append((*first, mask(field, n, step, z ^ field.mul(s, t), u, weight)))
    return tuple(ans)


def chain(tests, w):
    v = 1+2*w
    return sum(all((r & v).bit_count() % 2 for r in column)
               for column in tests) % 2


def failed(rows, w):
    return sum(not any((w >> (abs(x)-1)) & 1 == int(x > 0) for x in row)
               for row in rows)


def chain_spectrum(tests):
    """Exact normalized Walsh expansion. Exponential only in the affine rank."""
    def pin(g, r):
        ans = Counter()
        for a, c in g.items():
            ans[a] += c/2
            ans[a ^ (r >> 1)] += (c if r & 1 else -c)/2
        return {a: c for a, c in ans.items() if c}

    f = {0: F(1)}
    for column in tests:
        g = f
        for r in column:
            g = pin(g, r)
        for a, c in g.items():
            f[a] = f.get(a, 0) - 2*c
        f = {a: c for a, c in f.items() if c}
    return f


def totals(cost, signs, weights, size):
    """Seven coherent and incoherent return comparisons on identical words."""
    re = Counter()
    im = Counter()
    for w, weight in weights.items():
        signed = weight * signs[w]
        c = cost[w]
        for name, coeff, phase in (("full", signed, c % 4),
                                   ("omit-first", weight, c % 4),
                                   ("omit-cost", signed, 0),
                                   ("predicate", signed, 2*int(c == 0))):
            if phase % 2 == 0:
                re[name] += coeff*(1-phase)
            else:
                im[name] += coeff*(2-phase)
    out = {name: (re[name]**2+im[name]**2)/size
           for name in ("full", "omit-first", "omit-cost", "predicate")}
    # Uniform dephasing before H. Omitting the last sign picks frequency zero.
    out.update({k: F(1, size) for k in ("dephased", "omit-last", "omit-both")})
    return out


def score(n, rows, tests):
    weights = chain_spectrum(tests)
    assert sum(map(abs, weights.values())) <= 3**len(tests)
    result = totals({x: failed(rows, x) for x in weights},
                    {x: 1-2*chain(tests, x) for x in weights}, weights, 1 << n)
    assert all(0 <= x <= min(1, F(9**len(tests), 1 << n)) for x in result.values())
    return result


def dense(cost, bits):
    """Direct integer circuit, independent of the sparse implementation."""
    size = len(cost)
    signs = [1-2*(bits >> j & 1) for j in range(size)]
    out = {}
    for mode in ("full", "omit-first", "omit-last", "omit-both", "omit-cost",
                 "predicate"):
        re, im = [], []
        for j, c in enumerate(cost):
            first = 1 if mode in ("omit-first", "omit-both") else signs[j]
            if mode == "predicate":
                c = 2*int(c == 0)
            if mode == "omit-cost":
                c = 0
            re.append(first*(1, 0, -1, 0)[c % 4])
            im.append(first*(0, 1, 0, -1)[c % 4])
        re, im = transform(re), transform(im)
        last = [1]*size if mode in ("omit-last", "omit-both") else signs
        r = sum(x*y for x, y in zip(re, last))
        i = sum(x*y for x, y in zip(im, last))
        out[mode] = F(r*r+i*i, size**3)
    assert out['omit-last'] == out['omit-both'] == F(1, size)
    # Sum probabilities of the size incoherent first-candidate paths.
    out["dephased"] = F(sum(x*x for x in transform(signs)), size**3)
    assert out["dephased"] == F(1, size)
    return out


def exact_law(n, q):
    """Two equally spaced slots and two rows, with one shared final hash."""
    field = Field(q)
    # A uniform form has mean sign zero unless its argument vanishes.
    # Walsh inversion over masks gives all counts without q² evaluations.
    roots = [0]*(2 << n)
    for z in range(q):
        values = [0]
        x = z
        for j in range(n+1):
            values.extend([v ^ x for v in values])
            x = field.mul(x, field.mul(z, z))
        for i, value in enumerate(values):
            roots[i] += int(value == 0)
    row = Counter()
    for f, s in enumerate(transform(roots)):
        v, rem = divmod(q*s, len(roots))
        assert v >= 0 and not rem
        if v:
            row[sum((((1+2*w) & f).bit_count() % 2) << w for w in range(1 << n))] += v
    assert sum(row.values()) == q*q
    first = Counter()
    for a, u in row.items():
        for b, v in row.items():
            first[a & b] += u*v
    # Given nonzero final form, the second final slot's form is fresh.
    # At zero, BOTH products vanish. Keep the multiplicity of that address.
    out = Counter({0: q**7})
    for a, u in first.items():
        for b, v in first.items():
            out[a ^ b] += (u-q**3*int(a == 0))*v
    assert min(out.values()) >= 0 and sum(out.values()) == q**8
    return {a: v for a, v in out.items() if v}


def direct_law(n):
    counts = Counter()
    field = Field(4)
    seen = set()
    for address in product(range(4), repeat=8):
        tests = slots(field, n, 2, 2, 2, address)
        bits = sum(chain(tests, w) << w for w in range(1 << n))
        counts[bits] += 1
        if tests not in seen:
            seen.add(tests)
            f = chain_spectrum(tests)
            table = transform([1-2*(bits >> j & 1) for j in range(1 << n)])
            assert f == {w: F(x, 1 << n) for w, x in enumerate(table) if x}
    assert counts == exact_law(n, 4)
    print("ordinary addresses, distinct form tuples and sign tables", n,
          sum(counts.values()), len(seen), len(counts))


def gaps(n, rows, law):
    size = 1 << n
    cost = [failed(rows, w) for w in range(size)]
    scores = {}
    for bits in law:
        scores[bits] = dense(cost, bits)
        signs = [1-2*(bits >> j & 1) for j in range(size)]
        f = {w: F(x, size) for w, x in enumerate(transform(signs)) if x}
        assert scores[bits] == totals(cost, signs, f, size)
    keys = scores[0].keys()
    mean = {k: sum(law[a]*r[k] for a, r in scores.items())/sum(law.values())
            for k in keys}
    for w in range(size):
        mass = sum(law[a] for a in law if (a >> w) & 1)
        if not mass:
            yield w, cost[w], 0, None
            continue
        diff = {k: sum(law[a]*r[k] for a, r in scores.items()
                       if (a >> w) & 1)/mass - mean[k] for k in keys}
        for k in ("dephased", "omit-last", "omit-both"):
            assert not diff[k]
        # The only complete SAT query is in the predicate control.
        # Just before it the computational candidate distribution is uniform.
        omega = F(mass, sum(law.values()))
        assert omega*(diff["predicate"]-diff["omit-cost"])**2 <= (
            4*(1-omega)*F(cost.count(0), size))
        yield w, cost[w], omega, diff


def path_hits(n, rows):
    """Absolute path mass is uniform on all four-label sequences here."""
    yes = {w for w in range(1 << n) if not failed(rows, w)}
    count = 0
    for a, b, c, d in product(range(1 << n), repeat=4):
        possible = {a, b, c, d, a ^ b ^ c, a ^ b ^ d, a ^ c ^ d, b ^ c ^ d}
        count += bool(possible & yes)
    hit = F(count, 1 << (4*n))
    direct = F(len(yes), 1 << n)
    assert direct <= hit <= 8*direct
    return direct, hit


def path_term(tests, ternary, subsets):
    """One signed Walsh path, expanded before cancellations at equal frequencies."""
    x, value = 0, 1
    for column, subset in zip(tests, subsets, strict=True):
        ternary, use = divmod(ternary, 3)
        if use:
            value *= -1
            for i, r in enumerate(column):
                if subset >> i & 1:
                    x ^= r >> 1
                    if not r & 1:
                        value *= -1
    return x, value


def classical_bit(rows, tests, bits, terminal=0):
    """Fixed fair-bit clock. The mean of twice the bit minus one equals
    2^(n-k) times the terminal probability, k=ceil(log2(9^m)).
    """
    base = 3**len(tests)
    z = bits((base*base-1).bit_length())
    if z >= base*base:
        return bits(1)
    phase = 0
    for sign, code in zip((1, -1), divmod(z, base)):
        x, t = path_term(tests, code, (bits(len(c)) for c in tests))
        x ^= terminal
        phase += sign*(failed(rows, x)+2*chain(tests, x)+int(t == -1)*2)
    return int(phase % 4 == 0) if phase % 2 == 0 else bits(1)


def check_paths():
    """Collapse complete path histograms before drawing two independently."""
    for column in product(range(8), repeat=2):
        for column2 in product(range(8), repeat=2):
            tests = (column, column2)
            found = Counter()
            for code, s, t in product(range(9), range(4), range(4)):
                x, sign = path_term(tests, code, [s, t])
                found[x] += sign
            assert {x: F(v, 16) for x, v in found.items() if v} == chain_spectrum(tests)
    print("signed path histograms", 8**4, "at 144 paths each")
    # Enumerate all tapes (including unused bits) for a single comparison.
    tests = ((1, 3), (5, 6))
    rows = [(1, 2), (2,), (-1, -2)]
    total = 0
    for tape in range(1 << 16):
        def bits(n):
            nonlocal remainder
            remainder, chunk = divmod(remainder, 1 << n)
            return chunk
        remainder = tape
        total += 2*classical_bit(rows, tests, bits)-1
    assert F(total, 1 << 16) == F(4, 128)*score(2, rows, tests)["full"]
    print("classical signed expectation", F(total, 1 << 16))


def short():
    check_paths()
    for n in (2, 3, 4):
        direct_law(n)
    host = list(combinations(range(1, 5), 3))
    # Seven clauses per scope retain the restriction of (1,0,0,0).
    pos = [tuple(x*y for x, y in zip(scope, s)) for scope in host
           for s in product((-1, 1), repeat=3)
           if any((x == 1) == (y > 0) for x, y in zip(scope, s))]
    cases = {"unique": pos, "many": host, "none": pos+[(-1, 2, 3)]}
    for tag, rows in cases.items():
        print(tag, "direct and short-XOR", *path_hits(4, rows))
    for q in (4, 64, 1024):
        law = exact_law(3, q)
        tests = positive = blind = 0
        best = F(-1),
        terms = list(product((-1, 1), (-2, 2), (-3, 3)))
        for k in range(256):
            rows = [row for j, row in enumerate(terms) if (k >> j) & 1]
            for w, loss, mass, diff in gaps(3, rows, law):
                tests += 1
                if not mass:
                    blind += 1
                elif loss == 0:
                    positive += 1
                    best = max(best, (abs(diff["full"]), k, w))
        assert tests == 2048 and (q == 4 or positive == 1024)
        print(q, "target tests, true active, blind, max full on true", tests,
              positive, blind, float(best[0]), *best[1:])
        law = exact_law(4, q)
        for tag, rows in cases.items():
            table = list(gaps(4, rows, law))
            true = [x for x in table if not x[1]]
            assert len(true) == {"unique": 1, "many": 11, "none": 0}[tag]
            w, _, mass, diff = max((x for x in true or table if x[2]),
                                   key=lambda x: abs(x[-1]["full"]))
            print(q, tag, "target", w, "mass", str(mass),
                  "signed changes", *(round(float(diff[k]), 9)
                    for k in ("full", "omit-first", "omit-cost", "predicate")))


if __name__ == "__main__":
    short()
