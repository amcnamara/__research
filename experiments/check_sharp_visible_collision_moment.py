"""Bracket the optimal visible reverse moment from the actual two parity factors."""

from fractions import Fraction as F

from check_paired_winding_at_native_junctions import integer_h
from check_visible_parities_without_native_mediators import cell


def bracket_root(tau_squared, rare_squared, precision):
    def polynomial(s):
        return s**3 + tau_squared*s**2 - tau_squared*s - rare_squared
    lo, hi = F(0), F(1)
    assert polynomial(lo) < 0 < polynomial(hi)
    for _ in range(precision):
        middle = (lo + hi) / 2
        if polynomial(middle) <= 0:
            lo = middle
        else:
            hi = middle
    return lo, hi


def visible_controls(decorated):
    hs = integer_h(decorated)
    values, indices = cell(hs, 1, 2, 0, 0, True)
    sectors = [next(value for value, j in zip(values, indices) if j == i) for i in range(4)]
    tau = F(sectors[1], sectors[0])
    assert sectors[1] == sectors[2]
    rare = F(sectors[3], sectors[0])
    z = 1 + 2*tau + rare
    t2, v2 = tau*tau, rare*rare
    lo, hi = bracket_root(t2, v2, 75)
    low_cost = (1+lo)**2 * (1+2*t2/hi+v2/hi**2) / z**2
    high_cost = (1+hi)**2 * (1+2*t2/lo+v2/lo**2) / z**2
    assert F(123,100) < low_cost < high_cost < F(124,100)
    assert int(low_cost*10**12) == int(high_cost*10**12)
    for odds in (lo, hi, F(1, 2), F(2, 3), F(1)):
        q = [F(odds**i.bit_count(), (1+odds)**2) for i in indices]
        target = [F(value, sum(values)) for value in values]
        direct_cost = sum(8*p*p/mass for p, mass in zip(target, q))
        assert direct_cost == (1+odds)**2 * (1+2*t2/odds+v2/odds**2) / z**2
        escort = [8*p*p/(mass*direct_cost) for p, mass in zip(target, q)]
        # The difference on an individual row character has the sign of the cubic.
        difference = sum(mass/8-r for i,mass,r in zip(indices,q,escort) if i & 2)
        cubic = odds**3+t2*odds**2-t2*odds-v2
        assert difference == cubic/((1+odds)*(odds**2+2*t2*odds+v2))
        if odds in (lo, hi):
            for mask in range(32):
                if mask & 30 == 30:
                    continue
                entries = {}
                for raw, (mass, r) in enumerate(zip(q, escort)):
                    key = raw & mask
                    entries[key] = entries.get(key, 0) + mass/8-r
                assert all(abs(delta) < F(1, 1 << 68) for delta in entries.values())
    return int(lo*10**12), int(low_cost*10**12)


if __name__ == "__main__":
    for decorated in (False, True):
        print("Decorated, optimum odds and reverse cost at trillionth precision:",
              decorated, *visible_controls(decorated), flush=True)
