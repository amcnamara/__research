"""Exact finite controls for local Dirichlet bounds and heat-bath occupation times."""

from collections import defaultdict
from fractions import Fraction as F
from math import comb, factorial, prod


def positive_tridiagonal(diagonal, upper):
    """Symmetric LDL pivots with no numerical eigenvalue tolerance."""
    pivot = diagonal[0]
    assert pivot > 0
    for new_diagonal, edge in zip(diagonal[1:], upper):
        pivot = new_diagonal - edge * edge / pivot
        assert pivot > 0
    return len(diagonal)


def radial_certificate(n):
    # Each site refreshes at rate one. A live flip in either direction costs
    # rate 1/2. Unnormalized stationary shell weights are binomial integers.
    inside, boundary = n // 16, n // 8
    mass = [comb(n, w) for w in range(n + 1)]
    birth = [F(n-w, 2) for w in range(n + 1)]
    death = [F(w, 2) for w in range(n + 1)]
    conductance = [mass[w] * birth[w] for w in range(n)]
    assert conductance == [mass[w+1] * death[w+1] for w in range(n)]
    local = F(n - 3 * boundary, 4)
    # Centered local tests h_i=1/2-x_i provide a second killed certificate.
    # Their sum against f² pairs each cube edge as (f_x-f_y)(f_x+f_y).
    field_floor = F(n, 2) - boundary
    assert local < F(n, 2) and local * (n-local) < field_floor ** 2
    for profile in ([1] * (boundary+1), [(-2) ** w for w in range(boundary+1)]):
        f = profile + [0] * (n-boundary)
        norm = sum(p * v**2 for p, v in zip(mass, f))
        field = sum(mass[w] * (F(n, 2)-w) * f[w]**2 for w in range(n+1))
        energy = sum(c * (f[w]-f[w+1])**2 for w, c in enumerate(conductance))
        partner = sum(c * (f[w]+f[w+1])**2 for w, c in enumerate(conductance))
        assert field == sum(c * (f[w]**2-f[w+1]**2) for w, c in enumerate(conductance))
        assert field >= field_floor * norm and partner == n * norm - energy
        assert field**2 <= energy * partner
    for w in range(boundary + 1):
        # H_B W / W for W(w)=2^-w; setting W=0 outside B kills an exit.
        ratio = birth[w] * (1 if w == boundary else F(1, 2)) - death[w]
        assert ratio >= local
    diagonal = [mass[w] * (birth[w] + death[w] - local)
                for w in range(boundary + 1)]
    killed_pivots = positive_tridiagonal(diagonal, conductance[:boundary])

    decay = F(4, 5)
    phi = [decay ** max(0, w-inside) if w <= boundary else F(0) for w in range(n+1)]
    bulk_error = F(n, 2) * (1 / decay - 1) ** 2
    cutoff_error = F(n, 2) * phi[boundary] ** 2
    for w in range(n+1):
        error = F(0)
        if w < n:
            error += birth[w] * (phi[w] - phi[w+1]) ** 2
        if w:
            error += death[w] * (phi[w] - phi[w-1]) ** 2
        assert error <= bulk_error * phi[w] ** 2 + cutoff_error
    # E(phi f) <= 2 E(f) + sum_x pi_x f_x² sum_y q_xy (phi_x-phi_y)².
    potential, remainder = (local - bulk_error) / 2, cutoff_error / 2
    assert potential == F(n, 16)
    assert remainder == F(n, 4) * decay ** (2 * (boundary-inside))
    diagonal = [mass[w] * (birth[w] + death[w] + remainder - potential * (w <= inside))
                for w in range(n+1)]
    whole_pivots = positive_tridiagonal(diagonal, conductance)
    if n >= 64:
        assert remainder < potential
    return killed_pivots, whole_pivots


def literal_refresh(weights):
    """Both refresh outcomes for every site, including repeated holding moves."""
    n = len(weights).bit_length() - 1
    kernel, outcomes = [], []
    for x in range(1 << n):
        row = defaultdict(F)
        moves = []
        for i in range(n):
            y = x ^ (1 << i)
            pair = weights[x] + weights[y]
            for new in (x, y):
                prob = F(weights[new], n * pair)
                row[new] += prob
                moves.append((new, prob))
        assert sum(row.values()) == 1
        kernel.append(dict(row))
        outcomes.append(moves)
    for x, row in enumerate(kernel):
        for y, p in row.items():
            assert weights[x] * p == weights[y] * kernel[y][x]
    return kernel, outcomes


def positive_matrix(matrix):
    """Exact symmetric Schur complements on a full Boolean state space."""
    size = len(matrix)
    for i in range(size):
        pivot = matrix[i][i]
        assert pivot > 0
        for j in range(i+1, size):
            if matrix[j][i]:
                ratio = matrix[j][i] / pivot
                for k in range(j, size):
                    matrix[k][j] -= ratio * matrix[k][i]
    return size


def boolean_certificate(weights, kernel, potential, remainder):
    n = len(weights).bit_length() - 1
    matrix = []
    for x, row in enumerate(kernel):
        diagonal = n + remainder - potential * (x == 0)
        matrix.append([weights[x] * ((diagonal if x == y else 0) - n * row.get(y, 0))
                       for y in range(len(weights))])
    assert all(matrix[x][y] == matrix[y][x] for x in range(len(weights))
               for y in range(x))
    return positive_matrix(matrix)


def check_discrete_sandwich(weights, kernel, potential, remainder):
    n = len(weights).bit_length() - 1
    v = potential / n
    # exp(v/2) <= 1/(1-v/2). The larger rational diagonal here still obeys
    # d²(1-v)<=1, so it tests the one-attempt norm and dominates the true tilt.
    d = 1 / (1-v/2)
    assert v == F(1, 10) and d**2 * (1-v) < 1
    limit = 1 + d**2 * remainder / n
    factors = [d if x == 0 else F(1) for x in range(len(weights))]
    tilted = [{y: p * factors[x] * factors[y] for y, p in row.items()}
              for x, row in enumerate(kernel)]
    matrix = [[weights[x] * (limit * (x == y) - row.get(y, 0))
               for y in range(len(weights))] for x, row in enumerate(tilted)]
    count = positive_matrix(matrix)
    prefix = [F(1)] * len(weights)
    inner = [1 / f for f in factors]
    for steps in range(7):
        for x, mass in enumerate(weights):
            assert prefix[x] == factors[x] * inner[x]
            assert prefix[x]**2 * mass <= d**2 * limit**(2*steps) * sum(weights)
        # Count the state immediately before each attempted refresh.
        prefix = [factors[x]**2 * sum(p * prefix[y] for y, p in row.items())
                  for x, row in enumerate(kernel)]
        inner = [sum(p * inner[y] for y, p in row.items()) for row in tilted]
    return count, 7 * len(weights)


def literal_histogram(outcomes, start, depth):
    """Histogram of visits to zero, counting both ends of the path."""
    hist = [F(0)] * (depth+2)

    def visit(x, remaining, count, mass):
        count += x == 0
        if remaining == 0:
            hist[count] += mass
        else:
            for y, transition in outcomes[x]:
                visit(y, remaining-1, count, mass * transition)

    for x, p in enumerate(start):
        if p:
            visit(x, depth, 0, p)
    return hist


def histogram_steps(kernel, start, max_depth):
    frontier = {(x, int(x == 0)): p for x, p in enumerate(start) if p}
    histograms = []
    for depth in range(max_depth+1):
        hist = [F(0)] * (depth+2)
        for (_, count), prob in frontier.items():
            hist[count] += prob
        assert sum(hist) == 1
        histograms.append(hist)
        if depth < max_depth:
            nxt = defaultdict(F)
            for (x, count), p in frontier.items():
                for y, step in kernel[x].items():
                    nxt[y, count + (y == 0)] += p * step
            frontier = nxt
    return histograms


def poisson_terms(kernel, start, potential, degree):
    # e^(nT) E exp(v time_A) has Taylor derivatives mu (n P + v 1_A)^d 1.
    n = len(kernel).bit_length() - 1
    column = [F(1)] * len(kernel)
    terms = []
    for _ in range(degree+1):
        terms.append(sum(p * x for p, x in zip(start, column)))
        column = [n * sum(p * column[y] for y, p in row.items())
                  + potential * (x == 0) * column[x] for x, row in enumerate(kernel)]
    return terms


def check_path_laws(weights, kernel, outcomes, potential, remainder):
    n = len(weights).bit_length() - 1
    stationary = [F(w, sum(weights)) for w in weights]
    at_zero = [F(x == 0) for x in range(len(weights))]
    histogram_count = poisson_count = 0
    for start in (stationary, at_zero):
        histograms = histogram_steps(kernel, start, 6)
        for depth in range(4):
            literal = literal_histogram(outcomes, start, depth)
            assert literal == histograms[depth]
            # A discrete visit receives multiplier 3/2, including time zero.
            tilt = F(3, 2)
            column = [tilt if x == 0 else F(1) for x in range(len(weights))]
            for _ in range(depth):
                column = [(tilt if x == 0 else 1) * sum(p * column[y] for y, p in row.items())
                          for x, row in enumerate(kernel)]
            assert sum(p * x for p, x in zip(start, column)) == sum(
                p * tilt**j for j, p in enumerate(literal)
            )
            histogram_count += 1
        terms = poisson_terms(kernel, start, potential, 16)
        for d in range(7):
            # Conditional on j actual clock rings, the j+1 spacings are
            # uniform on their simplex. If l are spent at zero, the m-th
            # moment of the occupied time fraction is rising(l,m)/rising(j+1,m).
            actual = F(0)
            for j in range(d+1):
                m = d-j
                moment = sum(p * prod(range(l, l+m)) for l, p in enumerate(histograms[j]))
                moment /= prod(range(j+1, j+1+m))
                actual += comb(d, j) * n**j * potential**m * moment
            assert actual == terms[d]
            poisson_count += 1
        if start == stationary:
            # Enclose the actual continuous-time MGF at T=1/4 by a positive
            # series; the uniformized row sums are at most n+potential.
            time = F(1, 4)
            degree = len(terms)-1
            partial = sum(term * time**d / factorial(d) for d, term in enumerate(terms))
            bound = time * (n + potential)
            tail = bound ** (degree+1) / factorial(degree+1) / (1 - bound/(degree+2))
            target = sum(((n+remainder)*time)**d / factorial(d) for d in range(degree+1))
            assert partial + tail < target
    return histogram_count, poisson_count


def main():
    killed = radial = full = histogram = poisson = 0
    discrete_pivots = endpoints = 0
    for n in (16, 32, 64, 96, 128):
        k, r = radial_certificate(n)
        killed += k
        radial += r

    n = 5
    scopes = [sum(1 << ((i+j) % n) for j in range(3)) for i in range(n)]
    loss = [sum((x & scope) == 0 for scope in scopes) for x in range(1 << n)]
    assert len({loss[x] for x in range(1 << n) if x.bit_count() == 2}) == 2
    # The second fixture is the ordinary positive cyclic ternary clause law
    # at fugacity 1/2, with every Boolean bit resampled from its conditionals.
    for weights in ([1] * (1 << n), [2 ** (n-l) for l in loss]):
        kernel, outcomes = literal_refresh(weights)
        potential, remainder = F(1, 2), F(1, 16)
        full += boolean_certificate(weights, kernel, potential, remainder)
        pivots, words = check_discrete_sandwich(weights, kernel, potential, remainder)
        discrete_pivots += pivots
        endpoints += words
        h, p = check_path_laws(weights, kernel, outcomes, potential, remainder)
        histogram += h
        poisson += p
    print(f"{killed} killed and {radial} full radial LDL pivots, {full} full-word pivots")
    print(f"{discrete_pivots} discrete tilted pivots and {endpoints} endpoint identities")
    print(f"{histogram} literal path histograms and tilted transfers, "
          f"{poisson} continuous-time occupation coefficients, two stationary MGF enclosures")


if __name__ == "__main__":
    main()
