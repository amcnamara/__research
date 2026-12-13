"""Active binary chains, their two control laws and the scalar XOR reader."""

from collections import Counter
from fractions import Fraction as F
from functools import reduce
from itertools import product
from operator import xor

from near_uniform_protected_syndromes_by_affine_sampling import Field, symbol
from recovering_a_selector_from_a_public_scalar_prediction import spectrum

def small(m, mix):
    f = Field(4)
    labels = [5,6,9] if mix else [5]
    terms = {(i,j) for j in range(4) for i in range(j+1)
             if sum(((v >> i)&1) * ((v >> j)&1) for v in labels)%2}
    vals = {p:symbol(f,4,terms,p) for p in product(range(4), repeat=3)}
    live = sum(x != 0 for x in vals.values())
    counts = Counter()
    for u,d in product(vals,repeat=2):
        pts = list(f.sample(u,d,m))
        row = [vals[pt] for pt in pts]
        n = sum(x != 0 for x in row)
        flip = f.form(*pts[0][:2], 4)
        mark = (flip&3).bit_count() % 2
        counts['lines'] += 1
        counts['tag'] += mark
        counts['hits'] += n
        counts['touch'] += int(n > 0)
        counts['single'] += int(n == 1)
        counts['cancel'] += sum(n >= 2 and not f.eval(row,xi) for xi in range(1,4))
        counts['tag hits'] += mark*n
        counts['pairs'] += n*(n-1)
        for xi in range(4):
            y = f.eval(row,xi)
            for h in range(4):
                bit = (y&h).bit_count() % 2
                if bit:
                    assert h
                    counts['active'] += 1
                    counts['tag active'] += mark
                    counts['multi active'] += int(n >= 2)
    assert counts['hits'] == m*live*64 and counts['pairs'] == m*(m-1)*live*live

    triple = (F(counts['tag'],counts['lines']), F(counts['tag hits'],counts['hits']),
              F(counts['tag active'],counts['active']))
    print(m, mix, counts['active'], counts['cancel'], tuple(map(str,triple)))
    return counts['active'], counts['cancel'], triple


def multiplier(f, c, e, slots, xi=None):
    """Coefficient of b^e after fixing the origin/slope ratio c."""
    return reduce(xor, (f.mul(f.powers_table[c ^ i][e],
                              1 if xi is None else f.powers_table[xi][i])
                        for i in slots), 0)


def parity_test():
    f = Field(256)
    q = f.q
    f.powers_table = [list(f.powers(x, q)) for x in range(q)]
    slots = range(8)
    # Subsets of the three low bits form an affine cube. Every exponent
    # of binary weight below three cancels, for every ratio.
    absent = [e for e in range(q) if not any(multiplier(f,c,e,slots) for c in range(q))]
    assert all(e in absent for e in range(q) if e.bit_count() < 3)
    exps = [7,15,23,31]
    print("native invisible count", len(absent), "first four", absent[:4])
    bound = sum(exps)
    for t in range(1,256):
        active = [i for i in slots if (t >> i) & 1]
        # Check that at least one value of c recovers every padded index.
        assert any(all(multiplier(f,c,e,active) for e in exps)
                   for c in range(bound+1))
    print("nonempty subsets with all four padded coefficients exposed", 255)

    v = (1,0,1,1)
    coeff = [0]*32
    for e,x in zip(exps,v):
        coeff[e] = x
    values = [f.eval(coeff,z) for z in range(q)]
    for xi in (None, 2):
        c = next(c for c in range(q)
                 if all(multiplier(f,c,e,slots,xi) for e in exps))
        multipliers = [multiplier(f,c,e,slots,xi) for e in exps]
        spectra = []
        for b in range(q):
            data = [values[f.mul(c ^ i,b)] for i in slots]
            if xi is None:
                # Keep a nonzero mask slope. The Walsh phase can vary with b.
                masks = [f.mul(i,7) for i in slots]
                bits = [sum(((h ^ z)&x).bit_count() for z,x in zip(masks,data)) % 2
                        for h in range(q)]
            else:
                y = f.eval(data,xi)
                bits = [(h&y).bit_count() % 2 for h in range(q)]
            spectra.append(spectrum(bits))
        # Exhaust the sixteen candidates only in this small coefficient check.
        totals = {}
        for u in product((0,1), repeat=4):
            def y(b):
                return reduce(xor,(f.mul(a,f.powers_table[b][e])
                                   for a,e,s in zip(multipliers,exps,u) if s),0)
            totals[u] = sum(abs(r[y(b)]) for b,r in enumerate(spectra))
        assert totals[v] == q*q and max(r for u,r in totals.items() if u != v) <= 31*q
        print("slot parity", xi, c, max(totals,key=totals.get), totals[v])


def three_powers():
    p = F(1,2**19)
    r = 1-p
    gap = p*p*r**(3*649-2)/(2*(1-r**(3*649)))
    assert F(48,10**11) < gap < F(49,10**11)
    print("limiting three-power binary gap", float(gap))


if __name__ == "__main__":
    assert small(2,False) == (13536,324,(F(3,8),F(25,48),F(73,141)))
    assert small(2,True) == (14720,400,(F(3,8),F(43,80),F(61,115)))
    assert small(4,False) == (16992,1458,(F(3,8),F(43,96),F(80,177)))
    assert small(4,True) == (17680,1716,(F(3,8),F(73,160),F(511,1105)))
    parity_test()
    three_powers()
