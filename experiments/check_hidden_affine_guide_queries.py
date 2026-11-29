"""Exact transcript controls for an unknown affine support and relative guide scores.

The public core is a free bit. Quotient zero belongs to every support. A hidden
m-space W adds its other cosets, and every guide draw puts 1/D mass on them
collectively. The null guide is uniform on the public core. A shared translation
of the word coordinates changes none of the tests.
"""

from collections import defaultdict
from fractions import Fraction as F


def subspaces(q, m):
    spaces = {frozenset({0})}
    for _ in range(m):
        spaces = {space | frozenset(y ^ x for y in space)
                  for space in spaces for x in range(1, 1 << q) if x not in space}
    return sorted(spaces, key=lambda space: tuple(sorted(space)))


def score(word, space, D):
    quotient = word >> 1
    if not quotient:
        return F(1)
    if quotient not in space:
        return F(0)
    return F(1, (D-1)*(len(space)-1))


def guide_law(space, D):
    weights = {2*x+bit: score(2*x+bit, space, D) for x in space for bit in (0, 1)}
    total = sum(weights.values())
    return {word: w/total for word, w in weights.items()}


def action(history, selector, q):
    """A finite adaptive tree. Includes repeated queries, core probes and free stopping."""
    n = len(history)
    checksum = selector+sum((i+1)*(word+3*int(response))
                            for i, (_, word, response) in enumerate(history))
    if n >= 5 or (n > 1 and (checksum+2*n) % 6 == 0):
        return "report", 0
    if (checksum+3*n) % 5 < 2:
        return "draw", 0
    queried = [word for op, word, _ in history if op == "score"]
    if queried and checksum % 3 == 0:
        return "score", queried[-1] ^ 1   # A different public bit in the same coset.
    return "score", (checksum*3+n) % (2 << q)


def transcripts(space, D, q, selector):
    """Enumerate using the actual draw and score oracles, stopping at a discovery."""
    guide = guide_law(space, D)
    leaves = {}
    def visit(history, mass):
        op, word = action(history, selector, q)
        if op == "report":
            leaves[history] = mass
        elif op == "draw":
            for result, prob in guide.items():
                run = (*history, (op, result, 0))
                if result >> 1:
                    leaves[run] = mass*prob
                else:
                    visit(run, mass*prob)
        else:
            value = score(word, space, D)
            run = (*history, (op, word, value))
            if word >> 1 and value:
                leaves[run] = mass
            else:
                visit(run, mass)
    visit((), F(1))
    assert sum(leaves.values()) == 1
    return leaves


def check_transcripts():
    paths = trees = 0
    for q in (2, 3, 4):
        for m in range(1, q):
            spaces = subspaces(q, m)
            rho = F((1 << m)-1, (1 << q)-1)
            for z in range(1, 1 << q):
                assert F(sum(z in W for W in spaces), len(spaces)) == rho
            for D in (2, 5):
                s = F(D-1, D)
                for selector in range(16):
                    null = transcripts({0}, D, q, selector)
                    overlap = dict.fromkeys(null, F(0))
                    for W in spaces:
                        actual = transcripts(W, D, q, selector)
                        for run, mass in null.items():
                            t = sum(op == "draw" for op, _, _ in run)
                            probed = {word >> 1 for op, word, _ in run if op == "score" and word >> 1}
                            prediction = 0 if W & probed else mass*s**t
                            assert actual.get(run, 0) == prediction
                            overlap[run] += F(prediction, len(spaces))
                            paths += 1
                        trees += 1
                    for run, mass in null.items():
                        t = sum(op == "draw" for op, _, _ in run)
                        probed = {word >> 1 for op, word, _ in run if op == "score" and word >> 1}
                        assert overlap[run] >= mass*s**t*max(0, 1-len(probed)*rho)
    return paths, trees


def draw_budget(s, survival):
    """Two consecutive integer caps with precisely the requested mean null-guide survival."""
    assert 0 < survival <= 1
    n = 0
    while s**(n+1) > survival:
        n += 1
    short = (survival-s**(n+1))/(s**n-s**(n+1))
    return {n: short, n+1: 1-short}


def exact_report(space, q, D, caps, probe):
    """Query a fair nonzero coset if requested, then use at most N adaptive fresh calls.

    A hit reports the probed quotient. After a miss the first noncore draw is
    reported, with a fallback of zero. The public output bit is separately fair.
    """
    law = defaultdict(F)
    guide = guide_law(space, D)
    stay = guide[0]+guide[1]
    requests = range(1, 1 << q) if probe else (0,)
    for z in requests:
        if z and score(2*z, space, D):
            law[z] += F(1, len(requests))
            continue
        for n, prob in caps.items():
            residual = prob/len(requests)
            for _ in range(n):
                for word, weight in guide.items():
                    if word >> 1:
                        law[word >> 1] += residual*weight
                residual *= stay
            law[0] += residual
    return {2*z+i: p/2 for z, p in law.items() for i in (0, 1)}


def check_exact_reports():
    protocols = comparisons = 0
    for q in (2, 3, 4):
        for m in range(1, q):
            rho = F((1 << m)-1, (1 << q)-1)
            for D in (2, 3, 5):
                s = F(D-1, D)
                for probe in (0, 1):
                    caps = draw_budget(s, F(1, 1 << m)/(1-probe*rho))
                    mean_t = sum(n*p for n, p in caps.items())
                    rhs = F(1, 1 << m)+probe*rho
                    assert s**mean_t.numerator <= rhs**mean_t.denominator
                    assert (1-probe*rho)*sum(s**n*p for n, p in caps.items()) == F(1, 1 << m)
                    for W in [{0}, *subspaces(q, m)]:
                        words = exact_report(W, q, D, caps, probe)
                        assert words == {2*z+i: F(1, 2*len(W)) for z in W for i in (0, 1)}
                        comparisons += len(words)
                    protocols += 1
    return protocols, comparisons


def check_coherent_scores():
    # One Boolean score phase on the seven nonzero addresses, then diffusion.
    # Work in units of 1/sqrt(7); one final Boolean query verifies the answer.
    for W in [{0}, *subspaces(3, 1)]:
        signs = [1-2*score(2*z, W, 2) for z in range(1, 8)]
        mean = sum(signs)/7
        masses = [(2*mean-x)**2/7 for x in signs]
        assert sum(masses) == 1
        out = {0: F(1)}
        for z, p in enumerate(masses, 1):
            if score(2*z, W, 2):
                assert p == F(289, 343)
                out[z] = p*F(343, 578)
                out[0] -= out[z]
        assert out == {z: F(1, len(W)) for z in W}
    # This exact two-query protocol violates the classical Q coefficient.
    assert F(1, 2)+2*F(1, 7) < 1
    return 8


if __name__ == "__main__":
    paths, trees = check_transcripts()
    protocols, words = check_exact_reports()
    coherent = check_coherent_scores()
    print(f"{paths} null-path masses across {trees} adaptive score/draw trees; "
          f"{words} exact output atoms in {protocols} calibrated protocols; "
          f"{coherent} coherent two-query supports")
