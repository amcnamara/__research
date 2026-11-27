"""Finite checks for invariant few-register drivers and coherent physical pulses."""

from cmath import exp as phase
from collections import defaultdict
from fractions import Fraction
from itertools import product
from math import comb, exp, prod, sin, sqrt

from pair_transfer_gap_of_the_switch_scaffold import multiplicity, occupations


def rank_mod(rows, prime=1009):
    pivots = {}
    for row in rows:
        row = [value % prime for value in row]
        for index in sorted(pivots):
            if row[index]:
                factor = row[index]
                row = [(a - factor * b) % prime for a, b in zip(row, pivots[index])]
        if any(row):
            index = next(i for i, value in enumerate(row) if value)
            inv = pow(row[index], -1, prime)
            pivots[index] = [value * inv % prime for value in row]
    return len(pivots)


def parity_dimensions():
    cases = 0
    for n, t in product(range(2, 5), range(2, 8)):
        states = list(occupations(n, t))
        for k in (t-1, t):
            basis = [a[:-1] for a in occupations(n, k)]
            first = {}
            differences = []
            for state in states:
                row = [prod(comb(ni, ai) for ni, ai in zip(state, exponent))
                       for exponent in basis]
                parity = tuple(ni % 2 for ni in state)
                if parity in first:
                    differences.append([x-y for x, y in zip(row, first[parity])])
                else:
                    first[parity] = row
            # A lower bound on rational rank. Constants survive at all degrees,
            # and interpolation supplies one function per parity at degree t.
            nullity = len(basis) - rank_mod(differences)
            assert nullity == (1 if k < t else len(first))
            cases += 1
    return cases


def tensor_polynomials():
    cases = 0
    n, t, k = 3, 4, 2
    samples = list(product(range(n), repeat=k))
    tuples = list(product(range(n), repeat=t))
    for word in product((-1, 1), repeat=n):
        for source, dest in product(samples, repeat=2):
            # Matrix unit on the first k ordered tensor slots, then symmetrize.
            sums = defaultdict(int)
            for x in tuples:
                state = tuple(x.count(i) for i in range(n))
                if x[:k] == dest:
                    sums[state] += prod(word[i] for i in source + x[k:])
            for state in occupations(n, t):
                available = list(state)
                count = available[dest[0]]
                available[dest[0]] -= 1
                count *= available[dest[1]]
                ratio = Fraction(count * prod(word[i] for i in source+dest), t*(t-1))
                sign = prod(s**r for s, r in zip(word, state))
                assert Fraction(sums[state], multiplicity(state)) == sign * ratio
                cases += 1
    return cases


def midpoint_check(n, t):
    # Fourier-free projection: sum ordered amplitudes within each parity.
    weights = defaultdict(int)
    sums = defaultdict(lambda: [0, 0])
    cycle = [(1, 0), (0, 1), (-1, 0), (0, -1)]
    for state in occupations(n, t):
        parity = tuple(k % 2 for k in state)
        weight = multiplicity(state)
        real, imag = cycle[state[0] % 4]
        weights[parity] += weight
        sums[parity][0] += weight*real
        sums[parity][1] += weight*imag
    mass = sum(Fraction(a*a+b*b, weights[p]*n**t) for p, (a,b) in sums.items())
    a = 2*t*(n-1)/n**2
    eta = (1+exp(-2*t/n))**n-1
    assert 0 < mass < 1
    if eta < 1:
        assert float(mass) <= 2*exp(-a)*(1+exp(-a))**(n-1)/(1-eta)+1e-13
    return mass


def phase_gates():
    cases = 0
    n = 4
    words = [(1,)+fine for fine in product((1,-1), repeat=n-1)]
    size = len(words)
    characters = [[(-1)**((p & i).bit_count()) for i in range(size)] for p in range(size)]
    for t in (24, 60, 150, 900):
        gram = [Fraction(sum(w), n)**t for w in words]
        eigen = [float(sum(x*y for x, y in zip(gram, chi))) for chi in characters]
        assert min(eigen) > 0
        def invroot(c):
            coeff = [sum(x*y for x, y in zip(c, chi)) / (size*sqrt(lam))
                     for chi, lam in zip(characters, eigen)]
            return [sum(value*chi[j] for value, chi in zip(coeff, characters))
                    for j in range(size)]
        eta_tail = (1+exp(-2*(t-2)/n))**n-1
        eta = (1+exp(-2*t/n))**n-1
        for a,b in ((0,1),(1,3)):
            for phi in (0.31, -0.8):
                theta = phi*n/(2*t)
                sew = []
                for z in words:
                    row = []
                    for w in words:
                        sig = w[a]*w[b]
                        overlap = sum(zi*wi*(phase(1j*theta*sig) if i in (a,b) else 1)
                                      for i,(zi,wi) in enumerate(zip(z,w))) / n
                        row.append(overlap**t)
                    sew.append(row)
                states = characters + [[phase(1j*j*j) for j in range(size)]]
                for j, c0 in enumerate(states):
                    c = [value/sqrt(size) for value in c0]
                    d = invroot(c)
                    v = invroot([value*phase(1j*phi*w[a]*w[b]) for value,w in zip(c,words)])
                    overlap = sum(v[i].conjugate()*sew[i][j]*d[j]
                                  for i,j in product(range(size),repeat=2))
                    norm = sqrt(max(0., 2-2*overlap.real))
                    bound = abs(phi)*sqrt(n/t+2*n*n*eta_tail) + 2*eta
                    assert norm <= bound+1e-10
                    cases += 1
    return cases


def scaffold_energies():
    # Contract the ordered two-register bra, including both crossed terms.
    cases = 0
    for n in range(3, 7):
        walk = [[(2*int(i == j)+int((j-i) % n in (1,n-1)))/4
                 for j in range(n)] for i in range(n)]
        for w in product((-1,1), repeat=n):
            for angle in (0.25, 1.5707963267948966, 3.141592653589793):
                for sites in ((0,), (0,1)):
                    sig = 1 if len(sites) == 1 else w[0]*w[1]
                    f = [sign*(phase(1j*angle*sig) if i in sites else 1)/sqrt(n)
                         for i,sign in enumerate(w)]
                    observed = sum(walk[i][j] / n * abs((f[i]-f[j])*(f[i]+f[j])/2)**2
                                   for i,j in product(range(n), repeat=2))
                    crossing_mass = sum(walk[i][j]/n for i,j in product(range(n), repeat=2)
                                        if (i in sites) != (j in sites))
                    assert abs(observed-crossing_mass*sin(angle)**2/n**2) < 1e-14
                    if len(sites) == 1:
                        assert abs(observed-2*(1-walk[0][0])*sin(angle)**2/n**3) < 1e-14
                    cases += 1
    return cases


if __name__ == "__main__":
    dims = parity_dimensions()
    polynomials = tensor_polynomials()
    pulses = phase_gates()
    energies = scaffold_energies()
    masses = [float(midpoint_check(3, t)) for t in (3, 6, 12, 24, 48)]
    assert masses[-1] < 1e-10
    print(f"{dims} exact parity dimensions, {polynomials} local tensor entries, "
          f"{pulses} coherent phase gates, {energies} scaffold energies, "
          f"midpoint flat mass at N=3,t=48: {masses[-1]:.3g}")
