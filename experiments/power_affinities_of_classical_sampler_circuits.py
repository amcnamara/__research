"""Compare varied-prior conditional entropies with direct power affinities."""

from math import exp, log, log1p, pi, sin


def softplus(t):
    return max(t, 0.0) + log1p(exp(-abs(t)))


def kernel(log_atoms, s, z):
    value = 0.0
    for lp, lq in log_atoms:
        log_odds = z + lp - lq
        value += exp(lp + (1-s)*z)*softplus(-log_odds)
        value += exp(lq - s*z)*softplus(log_odds)
    return value


def entropy(masses):
    return -sum(p * log(p) for p in masses if p)


def verify():
    tiny = 2.0**-400
    pairs = [([1, 0], [0, 1]), ([0.5, 0.5], [0.5, 0.5]),
             ([1, 0, 0], [tiny, 0.3, 0.7]),
             ([0.6, 0.375, 0.025], [0, 0.25, 0.75]),
             ([0.125, 0, 0.875], [0.75, 0.25, 0])]
    worst = 0.0
    identities = comparisons = 0
    for p, q in pairs + [(q, p) for p, q in pairs]:
        atoms = [(log(x), log(y)) for x, y in zip(p, q) if x*y > 0]
        for s in (0.125, 0.25, 1/3, 0.5, 0.75, 0.875):
            target = sum(x**s * y**(1-s) for x, y in zip(p, q))
            step = 0.1
            total = sum(kernel(atoms, s, (j+0.5)*step) for j in range(-2600, 2600))
            estimate = s*(1-s)*sin(pi*s)/pi * step * total
            worst = max(worst, abs(target - estimate))
            assert abs(target - estimate) < 1e-10
            comparisons += 1
            for z in (-4, -1, 0, 2, 5):
                prior = 1 / (1 + exp(-z))
                a = [prior*x for x in p]
                b = [(1-prior)*y for y in q]
                h = entropy(a+b) - entropy([x+y for x, y in zip(a, b)])
                assert abs((exp((1-s)*z) + exp(-s*z))*h - kernel(atoms, s, z)) < 1e-11
                identities += 1
    print(f"{comparisons} power-affinity integrals and {identities} tagged entropies; max error {worst:.3g}")


if __name__ == "__main__":
    verify()
