"""Check the weighted color-discrepancy process and a microscopic change of path law."""

from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import ceil, expm1, log

from check_cold_native_passage_time import THETA, common_quantile
from interior_selector_marginal import A, private


def infection_generators():
    count = 0
    residual = float(1-THETA)
    for length in (4, 6, 8, 12):
        for spans in ((0,), (0, 1, 3), tuple(range(0, length, 2))):
            reads = [{j} for j in spans] + [set(spans), {0, length-1}]
            r = [sum(i in group for group in reads) for i in range(length)]
            w = [sum(2.0**-min(abs(i-j), length-abs(i-j))*r[j] for j in range(length))
                 for i in range(length)]
            assert max(w) <= 9 and sum(w) <= 3*sum(r)
            for initial in product(range(2), repeat=length):
                infected = sum(weight*bit for weight, bit in zip(w, initial))
                drift = variation = tilt = 0.0
                for i, (weight, bit) in enumerate(zip(w, initial)):
                    new_one = residual*max(initial[(i-1) % length], initial[(i+1) % length])
                    for next_bit, chance in ((0, 1-new_one), (1, new_one)):
                        delta = weight*(next_bit-bit)
                        drift += chance*delta
                        variation += chance*delta**2
                        tilt += chance*expm1(delta/100)
                assert drift <= -(1-4*residual)*infected + 1e-12
                assert variation <= 10*infected + 1e-12
                assert tilt <= -0.009*infected + 1e-12
                cost_tilt = sum(expm1(sum(initial[i] for i in group)/400) for group in reads)
                assert tilt+cost_tilt <= 1e-12
                count += 1
    return count


def physical_paths(shift):
    d = Q(342, 341)
    atoms = tuple(product(range(2), range(2), range(3), range(3)))
    weights = {(t, x, u, v): private(t or not x)[u][v]*(A+(v == (u+shift) % 3))
               for t, x, u, v in atoms}

    def set_at(word, i, value):
        return word[:i]+(value,)+word[i+1:]

    @lru_cache(maxsize=None)
    def law(word, i):
        w = [weights[set_at(word, i, val)] for val in range(2 if i < 2 else 3)]
        return tuple(Q(mass, sum(w)) for mass in w)

    @lru_cache(maxsize=None)
    def joint_draw(first, shadow, i):
        p, q = law(first, i), law(shadow, i)
        field = (Q(1, 5), Q(2, 5), Q(2, 5)) if i == 2 else (Q(1, 3),)*3
        left, right = (tuple((mass-THETA*base)/(1-THETA) for mass, base in zip(l, field))
                       for l in (p, q))
        out = Counter({(v, v): THETA*base for v, base in enumerate(field)})
        assert min(left+right) >= 0
        for pair, mass in common_quantile(left, right).items():
            out[pair] += (1-THETA)*mass
        assert tuple(sum(m for (j, _), m in out.items() if j == v) for v in range(3)) == p
        assert tuple(sum(m for (_, j), m in out.items() if j == v) for v in range(3)) == q
        return out

    cases = table_entries = 0
    for label in (0, 1):
        bits = (label, 1-label)
        start = (*bits, 1, shift)
        conditional = {w: m for w, m in weights.items() if w[:2] == bits}
        z = sum(conditional.values())
        thermal = Counter({w: Q(m, z) for w, m in conditional.items()})
        direct = [Counter({start: Q(1)}), thermal]
        initial = {(start, w, 0): (m, m) for w, m in thermal.items()}
        for scan in ((0, 2, 1, 3, 0), (3, 1, 2, 0, 3)):
            records = initial
            ordinary = direct.copy()
            for site in scan:
                updated = defaultdict(lambda: [Q(0), Q(0)])
                for (first, shadow, cost), (r_mass, p_mass) in records.items():
                    if site < 2:
                        pay = sum(i != j for i, j in zip(first[2:], shadow[2:]))
                        for v in range(2):
                            key = (set_at(first, site, v), set_at(shadow, site, v), cost+pay)
                            pr, pp = law(first, site)[v], law(shadow, site)[v]
                            assert pr <= pp*d**(2*pay)
                            updated[key][0] += r_mass*pr
                            updated[key][1] += p_mass*pp
                            cases += 1
                    else:
                        for (i, j), mass in joint_draw(first, shadow, site).items():
                            key = (set_at(first, site, i), set_at(shadow, site, j), cost)
                            updated[key][0] += r_mass*mass
                            updated[key][1] += p_mass*mass
                records = updated
                for layer in (0, 1):
                    next_law = Counter()
                    for w, mass in ordinary[layer].items():
                        for v, probability in enumerate(law(w, site)):
                            next_law[set_at(w, site, v)] += mass*probability
                    projection = Counter()
                    for state, masses in records.items():
                        projection[state[layer]] += masses[layer]
                    assert projection == next_law and sum(projection.values()) == 1
                    ordinary[layer] = next_law
                for (_, _, price), (mr, mp) in records.items():
                    assert mr <= mp*d**(2*price)
                table_entries += len(records)
    return cases, table_entries


def strengths():
    a = 591500001
    count = 0
    for q in (Q(1, 8), Q(1, 512), Q(1, 3500*18000000), Q(1, 2**140)):
        u = ceil(2*log(10**8/float(q)))+4
        z = q/(10**9*(u+1))
        delta = z/100
        j = ceil(10**8*(u+1)/q)
        # e^{-x} <= 2^{-floor x}, and e^{-x} <= 6/x^3 for the enormous J tests.
        assert 300*Q(1, 2**int(Q(9, 10)*u)) < q/10**7
        assert (u+3)*3*(Q(34200, 13*a*j))**3 < z
        assert 16*u*6*Q(2048, a*j)**3 < z/100
        assert 2*u*6*Q(8*342, a*j)**3 < a*j*q/10**7
        assert Q(a, 2560)*(Q(2, 5)*j*q-8*j*delta-4)-3 > a*j*q/10000
        assert 22*(u+1)*z*a*j+4*u*a+a*j*q/10**7 < a*j*q/10**6
        count += 6
    return count


if __name__ == "__main__":
    print("Weighted infection and read-generator states", infection_generators(), flush=True)
    paths = [physical_paths(s) for s in range(3)]
    print("Boolean likelihood factors and coupled record comparisons",
          tuple(map(sum, zip(*paths))), flush=True)
    print("Shell, prefix and tail budgets", strengths(), flush=True)
