"""Exact Boolean reconstruction from all signed triangles on a low-rank Gram."""

from fractions import Fraction as F
from itertools import combinations, product


def gram(vectors):
    return [[sum(a*b for a, b in zip(x, y)) for y in vectors] for x in vectors]


def triangle_slacks(a, b, c, unit=1):
    return (unit+a+b+c, unit+a-b-c, unit-a+b-c, unit-a-b+c)


def minimum_slack(g):
    return min(min(triangle_slacks(g[i][j], g[i][k], g[j][k]))
               for i, j, k in combinations(range(len(g)), 3))


def law_on_four(g):
    """Fix the anchor sign to +1, repeating the anchor to pad smaller tables."""
    sites = [*range(len(g)), *([0]*(4-len(g)))]
    h = [[F(g[i][j]) for j in sites] for i in sites]
    p = [(1-h[0][i+1])/2 for i in range(3)]
    q = [[(1-h[0][i+1]-h[0][j+1]+h[i+1][j+1])/4 for j in range(3)] for i in range(3)]
    q_sum = sum(q[i][j] for i, j in combinations(range(3), 2))
    t = max(0, *(sum(q[i][j] for j in range(3) if j != i)-p[i] for i in range(3)))
    assert t <= min(q[0][1], q[1][2], q[0][2], 1-sum(p)+q_sum)
    law = {}
    for bits in product((0, 1), repeat=3):
        active = [i for i, b in enumerate(bits) if b]
        if len(active) == 3:
            mass = t
        elif len(active) == 2:
            i, j = active
            mass = q[i][j]-t
        elif active:
            i, = active
            mass = p[i]-sum(q[i][j] for j in range(3) if j != i)+t
        else:
            mass = 1-sum(p)+q_sum-t
        assert mass >= 0
        if mass:
            word = (1, *(1-2*b for b in bits))
            assert all(word[i] == 1 for i in range(len(g), 4))
            law[word[:len(g)]] = mass
    assert sum(law.values()) == 1
    return law


def pair_means(law):
    n = len(next(iter(law)))
    return [[sum(p*w[i]*w[j] for w, p in law.items()) for j in range(n)] for i in range(n)]


def decode(g, eps):
    assert 0 <= eps <= F(1, 16) and minimum_slack(g) >= -eps
    reps, names = [], []
    for i in range(len(g)):
        for k, j in enumerate(reps):
            separation = 2*(1-abs(g[i][j]))
            if separation == 0 or separation < 13*eps:
                names.append((k, 1 if g[i][j] >= 0 else -1))
                break
        else:
            names.append((len(reps), 1))
            reps.append(i)
    assert len(reps) <= 4
    shrunk = [[1 if i == j else g[i][j]/(1+eps) for j in reps] for i in reps]
    small = law_on_four(shrunk)
    full = {tuple(s*w[k] for k, s in names): p for w, p in small.items()}
    realized = pair_means(full)
    error = max(abs(realized[i][j]-g[i][j]) for i, j in combinations(range(len(g)), 2))
    assert error <= 16*eps
    return len(reps), full, error


def grid_control():
    pairs = list(combinations(range(4), 2))
    triples = [[pairs.index(e) for e in combinations(t, 2)] for t in combinations(range(4), 3)]
    count = 0
    for vals in product(range(-2, 3), repeat=6):
        if any(min(triangle_slacks(*(vals[i] for i in ids), unit=2)) < 0 for ids in triples):
            continue
        h = [[F(i == j) for j in range(4)] for i in range(4)]
        for (i, j), a in zip(pairs, vals):
            h[i][j] = h[j][i] = F(a, 2)
        assert pair_means(law_on_four(h)) == h
        count += 1
    return count


def reconstruction():
    box = [tuple(F(s*d, 3) for s, d in zip(signs, (1, 2, 2)))
           for signs in product((-1, 1), repeat=3)]
    g0 = gram(box+box[::2])
    assert minimum_slack(g0) == 0
    reps, _, error = decode(g0, 0)
    assert reps == 4 and not error
    assert F(28, 13)**3 < 10
    noisy = box.copy()
    for i, (x, y, z) in enumerate(box):
        k = 300+i
        c, s = F(k*k-1, k*k+1), F(2*k, k*k+1)
        noisy.append((c*x-s*y, s*x+c*y, z))
    g = gram(noisy)
    assert all(g[i][i] == 1 for i in range(len(noisy)))
    eps = -minimum_slack(g)
    assert 0 < eps < F(1, 50)
    reps, law, error = decode(g, eps)
    assert reps == 4 and error > 0
    # Native weighted score on every signed nontrivial site triple.
    pred = 0
    costs = {w: 0 for w in law}
    weight = 0
    count = 0
    for triple in combinations(range(len(noisy)), 3):
        for twist in product((-1, 1), repeat=2):
            signed = (1, *twist)
            wt = 1+(sum(triple)+sum(signed))%5
            pred += wt*(1+sum(signed[i]*signed[j]*g[triple[i]][triple[j]]
                              for i, j in combinations(range(3), 2)))/4
            for w in law:
                costs[w] += wt*(len({a*w[i] for i, a in zip(triple, signed)}) == 1)
            weight += wt
            count += 1
    mean = sum(p*costs[w] for w, p in law.items())
    assert min(costs.values()) <= mean <= pred+12*eps*weight
    return count, eps, error


def wire_and_trace():
    b, p, v = ((1, 2, 2), (0, 3, 0), (1, -2, 2))
    h = gram([tuple(F(x, 3) for x in a) for a in (b, p, v)])
    assert (h[0][1], h[0][2], h[1][2]) == (F(2, 3), F(1, 9), F(-2, 3))
    assert minimum_slack(h) == -F(4, 9)
    for (i, j), value in zip(combinations(range(3), 2), (14, -1, -14)):
        assert abs(h[i][j]-F(value, 27)) == F(4, 27)
        h[i][j] = h[j][i] = F(value, 27)
    assert pair_means(law_on_four(h)) == h
    # Only the diagonal B,P commute. V is a reflection about (1,2,3);
    # its rank-one projector has all nonzero off-diagonals.
    b, p, ray = (1, -1, 1), (-1, 1, 1), (1, 2, 3)
    projector = [[F(x*y, 14) for y in ray] for x in ray]
    assert all(any((site[i]-site[j])*projector[i][j] for i, j in combinations(range(3), 2))
               for site in (b, p))
    law = {}
    for i in range(3):
        for result in (-1, 1):
            mass = projector[i][i] if result == 1 else 1-projector[i][i]
            law[b[i], p[i], result] = mass/3
    g = pair_means(law)
    assert g[0][1] == F(sum(x*y for x, y in zip(b, p)), 3)
    for j, site in enumerate((b, p)):
        assert g[j][2] == sum(x*(2*projector[i][i]-1) for i, x in enumerate(site))/3
    assert minimum_slack(g) >= 0


def simplex_control():
    g = [[1 if i == j else F(-1, 4) for j in range(5)] for i in range(5)]
    assert all(sum(row) == 0 for row in g)
    # The matrix equals (5I-J)/4, so its four contrast eigenvalues are 5/4.
    for i in range(4):
        contrast = [int(j == i)-int(j == 4) for j in range(5)]
        assert [sum(a*b for a, b in zip(row, contrast)) for row in g] == [F(5*x, 4) for x in contrast]
    assert minimum_slack(g) == F(1, 4)
    assert min(sum(w)**2 for w in product((-1, 1), repeat=5)) == 1
    law = {w: F(1, 10) for w in product((-1, 1), repeat=5) if sum(w) == -1}
    classical = pair_means(law)
    assert all(classical[i][j]-g[i][j] == F(1, 20) for i, j in combinations(range(5), 2))


if __name__ == "__main__":
    feasible = grid_control()
    rows, eps, error = reconstruction()
    wire_and_trace()
    simplex_control()
    print(f"{feasible} exact four-site grid laws, wire distance 4/27, simplex distance 1/20.")
    print(f"{rows} signed native rows on a 16-site rank-three control, four classes, "
          f"triangle deficit {float(eps):.6f}, realized entry error {float(error):.6f}.")
