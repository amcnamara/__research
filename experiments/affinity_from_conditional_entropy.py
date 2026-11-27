"""Independent numerical entropy integration and exact signed-filter controls."""
from fractions import Fraction as F
from math import cosh, exp, log, log2, pi, sqrt
from random import Random


def entropy(bits):
    return -sum(x * log2(x) for x in bits if x)


def kernel(log_prior_odds, p, q):
    r = exp(log_prior_odds)
    # Compute conditional entropy directly from posterior label probabilities.
    total = 0.0
    for a, b in zip(p, q):
        denom = r * a + b
        if denom:
            total += denom / (1+r) * entropy((r*a/denom, b/denom))
    return 2*cosh(log_prior_odds/2)*log(2)*total


def integrated(p, q, half_width=34, subdivisions=16):
    return sum(kernel((i + 0.5)/subdivisions, p, q)
               for i in range(-half_width*subdivisions, half_width*subdivisions)) / (4*pi*subdivisions)


def depth_controls():
    rng = Random(4519)
    tiny = 2.0**-512
    cases = [([1, 0], [0, 1]), ([0.5, 0.5], [0.5, 0.5]),
             ([1-tiny, tiny], [tiny, 1-tiny]), ([1, 0], [0.03, 0.97])]
    for _ in range(26):
        p = [rng.randrange(6) for _ in range(7)]
        q = [rng.randrange(7) for _ in range(7)]
        cases.append(([a/sum(p) for a in p], [a/sum(q) for a in q]))
    max_error = 0.0
    for p, q in cases:
        affinity = sum(sqrt(a*b) for a, b in zip(p, q))
        observed = integrated(p, q)
        max_error = max(max_error, abs(observed-affinity))
        # These finite cases give a tighter tolerance than the uniform mesh proof.
        assert abs(observed - affinity) < 1e-6
        for z in (-10.0, -2.0, 0.0, 1.0, 15.0):
            a = kernel(z, p, q)
            b = kernel(z+0.2, p, q)
            assert exp(-0.1)*a - 1e-12 <= b <= exp(0.1)*a + 1e-12
    return len(cases), max_error


def filters():
    # The magnitudes here have rational square roots and unit Euclidean norm.
    states = [[F(1), F(0), F(0), F(0)], [F(1,2)]*4,
              [F(3,5), F(4,5), F(0), F(0)]]
    phases = [(F(1), F(0)), (F(0), F(-1)), (F(-3,5), F(4,5)), (F(4,5), F(-3,5))]
    count = 0
    for a in states:
        for b in states:
            for shift in range(4):
                pa = [phases[(i+shift)%4] for i in range(4)]
                pb = [phases[(2*i+shift)%4] for i in range(4)]
                direct = sum(a[i]*b[i^shift]*sum(u*v for u, v in zip(pa[i], pb[i^shift]))
                             for i in range(4))
                result = F(0)
                for coord in (0, 1):
                    for left in (-1, 1):
                        for right in (-1, 1):
                            amplitudes = [a[i]*max(0, left*pa[i][coord]) for i in range(4)]
                            other = [b[i^shift]*max(0, right*pb[i^shift][coord]) for i in range(4)]
                            # Dummy outputs are distinct. Their amplitude product is zero.
                            assert sum(x*x for x in amplitudes) <= 1 and sum(x*x for x in other) <= 1
                            result += left*right*sum(x*y for x, y in zip(amplitudes, other))
                assert result == direct
                count += 1
    return count


if __name__ == '__main__':
    print("Integrated distribution pairs and largest numerical error:", depth_controls())
    print("Exact complex-phase real-overlap filter controls:", filters())
