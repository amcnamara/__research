"""Exact bridge and selector checks, plus the named marginal on two full positive rings."""

from fractions import Fraction
from itertools import product
from math import prod


A = 341
W = 3*A+1
IDENTITY = [[int(i == j) for j in range(3)] for i in range(3)]


def mul(left, right):
    return [[sum(left[i][k]*right[k][j] for k in range(3))
             for j in range(3)] for i in range(3)]


def power(mat, n):
    answer = IDENTITY
    while n:
        if n & 1:
            answer = mul(answer, mat)
        mat = mul(mat, mat)
        n >>= 1
    return answer


def private(c, probe=False, pin=False):
    fields = (1, 1, 1) if probe else (1, 2, 2)
    return [[fields[i]*(A + (i == c*j)) * int(not pin or i == 0)
             for j in range(3)] for i in range(3)]


def bridge(k, demand=0):
    return [[W**k-1+3*((i-j-demand) % 3 == 0) for j in range(3)] for i in range(3)]


def trace_chain(matrices):
    ans = IDENTITY
    for mat in matrices:
        ans = mul(ans, mat)
    return sum(ans[i][i] for i in range(3))


def exact_bridges():
    count = probe_count = 0
    for k, m in ((1, 2), (1, 3), (2, 4)):
        rho = Fraction(W**k+2, W**k-1)
        us = {}
        for controls in product(range(2), repeat=m):
            factors = []
            for j, c in enumerate(controls):
                probe = j == m-1
                edge = private(c, probe)
                con = bridge(k, int(probe))
                factors.append(mul(edge, con))
            z = trace_chain(factors)
            factors[-1] = mul(private(controls[-1], True, True), bridge(k, 1))
            prob = Fraction(trace_chain(factors), z)
            iso_prob = Fraction(A+1, W) if controls[-1] == 0 else Fraction(1, 3)
            assert abs(prob-iso_prob) <= rho**2-1
            normal = prod(sum(map(sum, private(c, i == m-1))) for i, c in enumerate(controls))
            us[controls] = Fraction(z, normal*W**(k*m))
            probe_count += 1
        for left in us:
            for right in us:
                distance = sum(a != b for a, b in zip(left, right))
                assert us[left] <= us[right]*rho**(2*distance)
                count += 1
    return count, probe_count


def work_controls(t, x, s, y, no):
    clauses = [t[0] or not x]
    for j, positive in enumerate((True, not no)):
        lit = x if positive else not x
        local = (t[j+1], not lit, s[j])
        for a, b in product(range(2), repeat=2):
            forbidden = (a, b, 1-(a & b))
            clauses.append(local != forbidden)
        clauses.append(not s[j] or lit)  # a three-literal clause with duplicated source literal
    clauses.extend(ti or not yi for ti, yi in zip(t, y))
    return tuple(map(int, clauses))


def all_words():
    for bits in product(range(2), repeat=9):
        yield bits[:3], bits[3], bits[4:6], bits[6:]


def equality_controls(t):
    return [int(not a or b) for a, b in ((t[0], t[1]), (t[1], t[0]), (t[1], t[2]),
                                         (t[2], t[1]), (t[2], t[0]), (t[0], t[2]))]


def exact_ideal():
    lam = Fraction(1, 64)
    coupling = 6
    tests = []
    for no in (False, True):
        hom = [Fraction(0), Fraction(0)]
        phase = [Fraction(0), Fraction(0)]
        minor = [Fraction(0), Fraction(0)]
        for t, x, s, y in all_words():
            tmaj = int(sum(t) >= 2)
            body = work_controls(t, x, s, y, no)
            defects = body.count(0) + coupling*equality_controls(t).count(0)
            mass = lam**defects
            majority_body = work_controls((tmaj,)*3, x, s, y, no)
            dist = sum(a != tmaj for a in t)
            assert mass <= lam**((2*coupling-5)*dist + majority_body.count(0))
            phase[tmaj] += mass
            if t[0] != tmaj:
                minor[tmaj] += mass
            if dist == 0:
                hom[tmaj] += mass
        assert hom[0] >= 1 and hom[0] <= (1+lam)**6
        assert hom[1] <= 64*lam if no else hom[1] >= 8
        for b in (0, 1):
            assert phase[b] <= hom[b]*(1+lam**(2*coupling-5))**3
            assert minor[b] < phase[b]/100
        tests.append(512)
    return sum(tests)


def norm_matrix(matrix, denominator):
    return [[v/denominator for v in row] for row in matrix]


def physical_named(no):
    # Compare a true ring at the printed 341/342 interactions. The integer
    # matrix identities are tested separately above. Repeated clauses are
    # powered after a common scaling, to keep the floating weights in range.
    k, repeat, coupling = 4, 32000, 6
    work_unit = (15*A+5)*W**k
    blocks = [power(norm_matrix(mul(private(c), bridge(k)), work_unit), repeat)
              for c in range(2)]
    equality_blocks = [power(b, coupling) for b in blocks]
    probe = [[norm_matrix(mul(private(c, True, pin), bridge(k, 1)), 3*W**(k+1))
              for c in range(2)] for pin in (False, True)]
    mass = pinned = selector = 0.0
    for t, x, s, y in all_words():
        factors = [blocks[c] for c in work_controls(t, x, s, y, no)]
        factors += [equality_blocks[c] for c in equality_controls(t)]
        prefix = IDENTITY
        for block in factors:
            prefix = mul(prefix, block)
        z = trace_chain([prefix, probe[0][t[0]]])
        mass += z
        pinned += trace_chain([prefix, probe[1][t[0]]])
        selector += t[0]*z
    result = pinned/mass
    assert abs(result - (Fraction(A+1, W)-Fraction(2, 3*W)*selector/mass)) < 1e-9
    return selector/mass, result


if __name__ == '__main__':
    bridges, probes = exact_bridges()
    selectors = exact_ideal()
    yes, no = physical_named(False), physical_named(True)
    assert no[1]-yes[1] > 1/(2*W)
    print(f"{bridges} exact bridge ratios, {probes} named conditional bounds, "
          f"{selectors} full Boolean selector comparisons; physical YES/NO "
          f"(selector, named zero) {yes!r}, {no!r}.")
