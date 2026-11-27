"""Exact controls of disjoint opposite-pole tests and sign-orbit overlap."""
from fractions import Fraction as F
from itertools import combinations, product
from math import comb
from collections import Counter


def count_tests():
    # Three disjoint four-site groups. On one view each has its own switch,
    # and on another all share a switch. The split count need only decrease.
    tests = [(0,1,2,3), (4,5,6,7), (8,9,10,11)]
    counts = Counter()
    for word in product(range(2), repeat=12):
        outcomes = [(word[i] ^ word[j], 1 ^ word[k] ^ word[l]) for i,j,k,l in tests]
        bad = sum(a*b for a,b in outcomes)
        optimal = min(sum(a for a,b in outcomes), sum(b for a,b in outcomes))
        assert bad <= optimal
        counts[bad] += 1
    assert counts == {h: comb(3,h)*3**(3-h)*64 for h in range(4)}
    return sum(counts.values())


def incidence_mean():
    # Each color is a matching, but endpoints recur in different colors.
    edges = [(0,1,0,0,1), (2,3,0,1,0), (4,5,0,1,1),
             (0,2,1,0,1), (1,4,1,0,1), (3,5,1,1,1)]
    def conditional(prefix):
        means = []
        for color in (0,1):
            fixed = [0,0]
            free = [0,0]
            for j,k,i,p,sign in edges:
                if i != color:
                    continue
                if max(j,k) < len(prefix):
                    fixed[p] += prefix[j] ^ prefix[k] ^ sign
                else:
                    free[p] += 1
            means.append(F(sum(comb(free[0],a)*comb(free[1],b)*
                               min(fixed[0]+a,fixed[1]+b)
                               for a in range(free[0]+1) for b in range(free[1]+1)),
                           2**sum(free)))
        return sum(means)/len(edges)

    exact = {}
    for w in product(range(2),repeat=6):
        exact[w] = F(min(sum((w[j]^w[k]^sign) for j,k,i,p,sign in edges if left[i] == p)
                         for left in product(range(2),repeat=2)),len(edges))
    checks = 0
    for k in range(7):
        for prefix in product(range(2),repeat=k):
            mean = sum(x for w,x in exact.items() if w[:k] == prefix)/2**(6-k)
            assert conditional(prefix) == mean
            checks += 1
    degrees = [(1,2),(2,1)]
    deviation = sum(F(sum(comb(a+b,s)*abs(s-b) for s in range(a+b+1)),2**(a+b))
                    for a,b in degrees)
    assert conditional(()) == F(1,4)-deviation/(2*len(edges))
    prefix = ()
    while len(prefix) != 6:
        prefix = min((prefix+(v,) for v in range(2)), key=conditional)
    assert exact[prefix] <= conditional(())
    return checks


def inverse(a):
    n = len(a)
    rows = [list(row)+[F(i==j) for j in range(n)] for i,row in enumerate(a)]
    for j in range(n):
        lead = next(i for i in range(j,n) if rows[i][j])
        rows[j],rows[lead] = rows[lead],rows[j]
        scale = rows[j][j]
        rows[j] = [val/scale for val in rows[j]]
        for i in range(n):
            if i != j:
                scale = rows[i][j]
                rows[i] = [x-scale*y for x,y in zip(rows[i],rows[j])]
    return [r[n:] for r in rows]


def orbit(n,t,passing):
    words = list(product((1,-1),repeat=n-1))
    powers = [[F(1+sum(x*y for x,y in zip(a,b)),n)**t for b in words] for a in words]
    rowsum = sum(abs(x) for x in powers[0][1:])
    assert max(sum(map(abs,row))-1 for row in powers) == rowsum < F(1,3)
    # Normalized coherent input on the span of all sign powers. The coefficients
    # stay the same in every encoding. Also test a single sign power below.
    checks = 0
    for coeff in [[i%3-1 for i in range(len(words))],[1]+[0]*(len(words)-1)]:
        amplitudes = [sum(x*y for x,y in zip(row,coeff)) for row in powers]
        norm = sum(x*y for x,y in zip(amplitudes,coeff))
        success = F(0)
        for g in range(len(words)):
            indices = [g^w for w in passing]
            principal = [[powers[i][j] for j in indices] for i in indices]
            inv = inverse(principal)
            overlaps = [amplitudes[i] for i in indices]
            prob = sum(x*inv[i][j]*y for i,x in enumerate(overlaps)
                       for j,y in enumerate(overlaps))/norm
            assert 0 <= prob <= 1
            assert prob <= sum(x*x for x in overlaps)/(norm*(1-rowsum))
            success += prob
            checks += 1
        assert success <= len(passing)*(1+rowsum)/(1-rowsum)
    return checks


def compressed_native_control():
    from cmath import exp
    from math import atan2, cos, sin, sqrt

    n, t = 5, 20
    checks = [((0, 1, 1), (2, 3, 1)), ((0, 1, -1), (2, 4, 1)),
              ((0, 3, 1), (1, 4, -1)), ((0, 2, 1), (3, 4, 1)),
              ((1, 2, -1), (3, 4, -1))]
    words = [(1,) + word for word in product((1, -1), repeat=n - 1)]
    count = len(words)
    all_words = range(count)

    def amplitude(word, test):
        (i, j, a), (k, l, b) = test
        return F((word[i] - a * word[j]) * (word[k] - b * word[l]), 4)

    amplitudes = [[amplitude(w, test) for test in checks] for w in words]
    gram = [[F(sum(x*y for x, y in zip(w, v)), n) for v in words] for w in words]
    energy = [[gram[i][j] ** (t - 2) *
               sum(x*y for x, y in zip(amplitudes[i], amplitudes[j])) / len(checks)
               for j in all_words] for i in all_words]
    cost = [energy[i][i] for i in all_words]
    assert sum(cost) / count == F(1, 4)
    assert all(abs(energy[i][j]) <= abs(gram[i][j]) ** (t - 2)
               for i, j in product(all_words, repeat=2))
    assert any(energy[i][j] for i in all_words for j in range(i))
    eta = sum(abs(x) ** t for x in gram[0][1:])
    eta2 = sum(abs(x) ** (t - 2) for x in gram[0][1:])
    xi = float((eta + eta2) / (1 - eta))

    # The Gram is a group convolution. Its normalized Walsh vectors give the
    # inverse square root without a floating-point eigendecomposition.
    def character(a, b):
        return (-1) ** ((a & b).bit_count() % 2)
    eigenvalues = [sum(character(a, j) * gram[0][j] ** t for j in all_words)
                   for a in all_words]
    inverse_root = [sum(character(a, j) / sqrt(float(eigenvalues[a])) for a in all_words) / count
                    for j in all_words]
    scaled = [[sum(inverse_root[i ^ p] * float(energy[p][q]) * inverse_root[q ^ j]
                   for p, q in product(all_words, repeat=2))
               for j in all_words] for i in all_words]
    # Diagonalize the small real symmetric compression with plane rotations.
    mat = [row[:] for row in scaled]
    vecs = [[float(i == j) for j in all_words] for i in all_words]
    for _ in range(20 * count ** 2):
        p, q = max(combinations(all_words, 2), key=lambda ij: abs(mat[ij[0]][ij[1]]))
        if abs(mat[p][q]) < 1e-14:
            break
        angle = atan2(2 * mat[p][q], mat[p][p] - mat[q][q]) / 2
        c, s = cos(angle), sin(angle)
        a, h, b = mat[p][p], mat[p][q], mat[q][q]
        mat[p][p], mat[q][q] = c*c*a + 2*c*s*h + s*s*b, s*s*a - 2*c*s*h + c*c*b
        mat[p][q] = mat[q][p] = 0.0
        for j in all_words:
            if j != p and j != q:
                x, y = mat[j][p], mat[j][q]
                mat[p][j] = mat[j][p] = c*x + s*y
                mat[q][j] = mat[j][q] = -s*x + c*y
            x, y = vecs[j][p], vecs[j][q]
            vecs[j][p], vecs[j][q] = c*x + s*y, -s*x + c*y
    residual = max(abs(sum(scaled[i][h] * vecs[h][j] for h in all_words) -
                       mat[j][j] * vecs[i][j]) for i, j in product(all_words, repeat=2))
    assert residual < 1e-12
    a, slack = 0.22, 0.02
    below = [k for k in all_words if mat[k][k] <= a]
    good = [j for j in all_words if float(cost[j]) <= a + slack]
    assert len(below) > sum(x == 0 for x in cost) and len(good) < count
    leakage = sum(vecs[j][k] ** 2 for j in all_words if j not in good for k in below)
    # Here even the easier-to-compute Frobenius norm fits the operator bound.
    assert 0 < leakage <= (xi / slack) ** 2
    # Group-averaging a projector gives a convolution. Each eigenvalue of
    # that average is the original projector probability in a Walsh vector.
    for char in all_words:
        projected = sum(sum(character(char, j) * vecs[j][k] for j in all_words) ** 2
                        for k in below) / count
        assert projected <= (sqrt(len(good) / count) + xi / slack) ** 2
        modes = [sum(character(char, j) * vecs[j][k] for j in all_words) / sqrt(count)
                 for k in all_words]
        for time in (1, 5, 11):
            evolved = [sum(vecs[j][k] * exp(-1j * time * mat[k][k]) * modes[k]
                           for k in all_words) for j in all_words]
            diagonal = [exp(-1j * time * float(cost[j])) * character(char, j) / sqrt(count)
                        for j in all_words]
            assert sum(abs(x-y)**2 for x, y in zip(evolved, diagonal)) <= (time * xi)**2
            assert sum(abs(evolved[j])**2 for j in good) <= (sqrt(len(good)/count) + time*xi)**2
    return count ** 2, len(below), count, 3 * count


if __name__ == "__main__":
    print(f"{incidence_mean()} exact conditional native losses")
    settings = count_tests()
    checks = orbit(4, 12, [0,1,4]) + orbit(5, 16, [0,2,3,5])
    print(f"{settings} right words with exact binomial failures and {checks} "
          "rational coherent-state projection probabilities")
    print("matrix elements, low-energy levels, average eigenvalues, coherent evolutions:",
          compressed_native_control())
