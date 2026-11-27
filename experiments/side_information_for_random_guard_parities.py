"""Finite controls for collision bounds and duplicate-aware affine phase tests."""

from collections import Counter, defaultdict
from itertools import product
from math import copysign, sqrt


def close(a, b):
    assert abs(a - b) < 2e-9, (a, b)


def sign(s, x):
    return -1 if (s & x).bit_count() % 2 else 1


def symmetric_eigenvalues(matrix):
    """Jacobi rotations for the small real symmetric matrices in these controls."""
    a = [list(row) for row in matrix]
    n = len(a)
    for _ in range(80 * n * n):
        p, q = max(((i, j) for i in range(n) for j in range(i)),
                   key=lambda ij: abs(a[ij[0]][ij[1]]))
        if abs(a[p][q]) < 1e-13:
            return [a[i][i] for i in range(n)]
        t0 = (a[q][q] - a[p][p]) / (2 * a[p][q])
        t = copysign(1 / (abs(t0) + sqrt(1 + t0 * t0)), t0)
        c = 1 / sqrt(1 + t * t)
        s = t * c
        app, aqq, apq = a[p][p], a[q][q], a[p][q]
        a[p][p], a[q][q] = app - t * apq, aqq + t * apq
        a[p][q] = a[q][p] = 0
        for l in range(n):
            if l in (p, q):
                continue
            lp, lq = a[l][p], a[l][q]
            a[l][p] = a[p][l] = c * lp - s * lq
            a[l][q] = a[q][l] = s * lp + c * lq
    raise ArithmeticError("Jacobi iteration failed to converge")


def hermitian_distance(a):
    # Realification duplicates every Hermitian eigenvalue.
    real = [[v.real for v in row] + [-v.imag for v in row] for row in a]
    real += [[v.imag for v in row] + [v.real for v in row] for row in a]
    return sum(abs(x) for x in symmetric_eigenvalues(real)) / 4


def positive_root(counts):
    if len(counts) < 2:
        return 0.0
    lo, hi = 0, sum(counts)
    for _ in range(53):
        mid = (lo + hi) / 2
        if sum(m / (m + mid) for m in counts) > 1:
            lo = mid
        else:
            hi = mid
    return (lo + hi) / 2


def affine_control(n, basis, offset, k):
    D = 1 << n
    flat = [offset]
    for vector in basis:
        flat += [x ^ vector for x in flat]
    q = len(flat)
    assert len(set(flat)) == q
    total_opt = total_span = 0.0
    improvement = False
    for rows in product(range(D), repeat=k):
        classes = defaultdict(list)
        for i, r in enumerate(rows):
            classes[tuple(sign(r, v) for v in basis)].append(i)
        opt = span = 0.0
        helstrom = [[0.0] * k for _ in rows]
        for group in classes.values():
            mult = Counter(rows[i] for i in group)
            lam = positive_root(list(mult.values()))
            opt += lam / k
            span += (len(group) - sum(m * m for m in mult.values()) / len(group)) / k
            if lam:
                vector = [sign(rows[i], offset) / (mult[rows[i]] + lam) for i in group]
                norm = sum(v * v for v in vector)
                for i, u in zip(group, vector):
                    for j, v in zip(group, vector):
                        helstrom[i][j] = u * v / norm
        delta = [[(sum(sign(r ^ s, x) for x in flat) / q - int(r == s)) / k
                  for s in rows] for r in rows]
        close(opt, sum(abs(v) for v in symmetric_eigenvalues(delta)) / 2)
        assert span <= opt + 1e-10
        improvement |= opt > span + 1e-8
        base = sum(helstrom[i][j] for i in range(k) for j in range(k)
                   if rows[i] == rows[j]) / k
        for x in flat:
            score = sum(helstrom[i][j] * sign(rows[i] ^ rows[j], x)
                        for i in range(k) for j in range(k)) / k - base
            close(score, opt)
        total_opt += opt
        total_span += span
    average = total_opt / D**k
    occupancy = 1 - q / k * (1 - (1 - 1 / q)**k)
    close(total_span / D**k, (1 - q / D) * occupancy)
    assert average <= min(occupancy, 1 - q / D, (k - 1) * (1 / q - 1 / D) / 2) + 1e-9
    if q < D and k >= 3:
        assert improvement
    return D**k


def cq_control():
    # Four positive subnormalized qubit operators whose sum is diagonal.
    numerators = [((1, 1), (1, 1)), ((1, -1), (-1, 1)),
                  ((3, 1j), (-1j, 1)), ((1, -1j), (1j, 1))]
    a = [[[z / 10 for z in row] for row in state] for state in numerators]
    tau = [0.6, 0.4]
    c = [[[state[i][j] / (tau[i] * tau[j])**0.25 for j in range(2)]
          for i in range(2)] for state in a]
    collision = sum(abs(z)**2 for state in c for row in state for z in row)
    pgm = [[[state[i][j] / sqrt(tau[i] * tau[j]) for j in range(2)]
            for i in range(2)] for state in a]
    for i, j in product(range(2), repeat=2):
        close(sum(measure[i][j] for measure in pgm), int(i == j))
    close(collision, sum(state[i][j] * measure[j][i] for state, measure in zip(a, pgm)
                         for i, j in product(range(2), repeat=2)))
    D = 4
    k = 3
    joint_guess = [[sum(a[x][i][j] * pgm[g][j][i] for i, j in product(range(2), repeat=2)).real
                    for g in range(D)] for x in range(D)]
    weighted_sum = distance_sum = guessed_advantage = 0
    for rows in product(range(D), repeat=k):
        size = 2 * k
        delta = [[0j] * size for _ in range(size)]
        weighted = 0.0
        for u, v in product(range(size), repeat=2):
            i, h = divmod(u, 2)
            j, l = divmod(v, 2)
            s = rows[i] ^ rows[j]
            # Direct cq difference, with the uniform-word baseline at these masks.
            conditional_base = sum(sign(s, x) for x in range(D)) / D
            value = sum((sign(s, x) - conditional_base) * a[x][h][l]
                        for x in range(D)) / k
            delta[u][v] = value
            cw = sum(sign(s, x) * c[x][h][l] for x in range(D)) / k if s else 0
            close(cw, value / (tau[h] * tau[l])**0.25)
            weighted += abs(cw)**2
        distance = hermitian_distance(delta)
        assert 2 * distance <= sqrt(k * weighted) + 1e-9
        weighted_sum += weighted
        distance_sum += distance
        for g in range(D):
            overlaps = [(sum(sign(r, g ^ x) for r in rows) / k)**2 for x in range(D)]
            baseline = sum(overlaps) / D
            guessed_advantage += sum(joint_guess[x][g] * (overlaps[x] - baseline) for x in range(D))
    close(weighted_sum / D**k, (k - 1) / k * (collision - 1 / D))
    close(guessed_advantage / D**k, (1 - 1 / k) * (collision - 1 / D))
    assert distance_sum / D**k <= sqrt((k - 1) * (collision - 1 / D)) / 2 + 1e-9
    return D**k, collision, distance_sum / D**k


def global_mass_control():
    D = 8
    direction = 3
    for outside in (0, 1 / 8, 1 / 2):
        def entry(s):
            amplitude = 1 / 2 if sign(s, direction) == 1 else outside
            return sign(s, 5) * amplitude
        scores = [0.0] * D
        for i, j in product(range(D), repeat=2):
            s = i ^ j
            # Trace of [[1/2,g],[g,1/2]] against the ideal address state.
            probs = [1 / 2 + entry(s) * sign(s, x) for x in range(D)]
            baseline = sum(probs) / D
            for x, p in enumerate(probs):
                scores[x] += (p - baseline) / D**2
        mass = sum(a * a for a in scores)
        leakage = sum(entry(s)**2 for s in range(D) if sign(s, direction) == -1) / D
        close(mass, sum(entry(s)**2 for s in range(1, D)) / D)
        close(mass, (1 / 2 - 1 / D) / 4 + leakage)
        if not outside:
            for x in range(D):
                close(scores[x], scores[x ^ direction])


if __name__ == "__main__":
    count = sum(affine_control(*case) for case in [
        (2, [], 2, 3), (2, [3], 2, 4), (2, [1, 2], 0, 3),
        (3, [5, 6], 1, 3), (3, [5], 3, 4)])
    masks, collision, distance = cq_control()
    global_mass_control()
    print(f"{count} affine mask lists, {masks} complex cq mask lists")
    print(f"PGM success {collision:.8f}, cq trace advantage {distance:.8f}")
