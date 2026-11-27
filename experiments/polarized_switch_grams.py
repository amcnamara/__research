"""Finite checks of switch-bias coupling, localized cycle inequalities, and pinning."""

from fractions import Fraction as F
from itertools import combinations, product
from math import pi


def angular_tests():
    # Directions are vertices of a regular hexagon. The six open hyperplane
    # sectors have equal mass, so the rounded gate loss is exactly rational.
    cosines = [F(1), F(1, 2), F(-1, 2), F(-1), F(-1, 2), F(1, 2)]
    graph = [(0, 1, 0, -1), (2, 3, 0, 1), (0, 2, 1, 1), (1, 3, 1, -1)]
    count = 0
    for signs in product((-1, 1), repeat=4):
        for tail in product(range(6), repeat=3):
            directions = (0,) + tail
            bounds = [[F(-1), F(1)] for _ in range(2)]
            correlations = []
            for edge, sigma in zip(graph, signs):
                j, k, i, pole = edge
                corr = sigma * cosines[(directions[j] - directions[k]) % 6]
                correlations.append(corr)
                if pole == 1:
                    bounds[i][0] = max(bounds[i][0], -corr)
                else:
                    bounds[i][1] = min(bounds[i][1], corr)
            if any(lo > hi for lo, hi in bounds):
                continue
            for x in product(*(set(span) for span in bounds)):
                active = [e for e, (_, _, i, t) in enumerate(graph)
                          if t * (1 if x[i] >= 0 else -1) == -1]
                loss = 0
                for direction in range(6):
                    spins = [1 if (d - direction) % 6 < 3 else -1 for d in directions]
                    loss += sum(spins[graph[e][0]] * spins[graph[e][1]] != signs[e] for e in active)
                loss = F(loss, 6 * len(graph))
                mass = sum(abs(x[i]) for _, _, i, _ in graph) / len(graph)
                active_mass = sum((abs(x[graph[e][2]]) for e in active), F(0)) / len(graph)
                assert all(correlations[e] >= abs(x[graph[e][2]]) for e in active)
                assert abs(2 * active_mass - mass) == 0  # Each color has balanced poles.
                assert float(loss) <= .25 - float(mass) / (2 * pi) + 1e-12
                count += 1
    return count


def forest_pins():
    n = 11
    # A single negative right cycle with disjoint repeated edges of each color.
    colors = [0, 1, 2, 3, 4, 0, 1, 2, 3, 4, 5]
    poles = [-1] * 5 + [1] * 6
    signs = [-1] + [1] * (n - 1)
    count = 0
    for x in product((-1, 0, 1), repeat=6):
        if sum(x[i] != 0 for i in colors) + 1 >= n:
            continue
        adj = [[] for _ in range(n)]
        for e, (i, t, sign) in enumerate(zip(colors, poles, signs)):
            j, k = e, (e+1) % n
            if x[i] * t == -1:
                adj[j].append((k, sign))
                adj[k].append((j, sign))
        vector = {}
        for root in range(n):
            if root in vector:
                continue
            vector[root] = (root, 1)
            stack = [root]
            while stack:
                u = stack.pop()
                for v, sign in adj[u]:
                    expected = (root, sign * vector[u][1])
                    if v in vector:
                        assert vector[v] == expected
                    else:
                        vector[v] = expected
                        stack.append(v)
        for e, (i, t, sign) in enumerate(zip(colors, poles, signs)):
            (r, a), (s, b) = vector[e], vector[(e+1) % n]
            assert sign * (a*b if r == s else 0) >= -t*x[i]
        count += 1
    return count


def fair_threshold():
    # The positive Perron vector is level-invariant. For the tridiagonal on
    # levels at eigenvalue w-2, the off-diagonal products are r*(w-r+1).
    count = 0
    for w in range(2, 42):
        prev, determinant = 1, w-2
        earlier_positive = True
        for t in range(w+1):
            if t:
                prev, determinant = determinant, (w-2)*determinant - t*(w-t+1)*prev
            psd = earlier_positive and determinant >= 0
            assert psd == (t <= w//2-1)
            earlier_positive &= determinant > 0
            count += 1
    return count


def localized_biased_moments():
    # Compare every entry in the unnormalized centered-monomial basis
    # to the direct expectation over raw guards. Exterior variables are included.
    probs = [F(1,5), F(4,5), F(1,5), F(4,5), F(2,3)]
    basis = [frozenset(s) for r in range(3) for s in combinations(range(5), r)]
    atoms = []
    for bits in product((0,1), repeat=5):
        wt = F(1)
        for xi, p in zip(bits, probs):
            wt *= p if xi else 1-p
        values = {}
        for S in basis:
            val = F(1)
            for i in S:
                val *= bits[i]-probs[i]
            values[S] = val
        atoms.append((wt * (sum(bits[:4])-1), values))
    count = 0
    for S, T in product(basis, repeat=2):
        val = sum(wt * vs[S] * vs[T] for wt, vs in atoms)
        var = F(1)
        for i in S | T:
            var *= probs[i] * (1-probs[i])
        if S == T:
            var *= sum((1-p if i in S else p) for i,p in enumerate(probs[:4]))-1
        elif len(S ^ T) != 1 or not (S ^ T) <= set(range(4)):
            var = 0
        assert var == val
        count += 1

    # Large genuinely biased laws: all linear-square tests by the exact Schur
    # complement. A negative cycle can have every right completion fail.
    for w, delta in [(128,F(1,4)), (320,F(1,10)), (1024,F(1,32))]:
        for opposite in range(w+1):
            mu = (w-opposite)*delta + opposite*(1-delta)
            var = delta*(1-delta)
            schur = mu-1 - var*((w-opposite)/(mu-2*delta) + opposite/(mu-2*(1-delta)))
            assert schur >= 0
            count += 1
    return count


if __name__ == '__main__':
    print(f'{angular_tests()} polarized hyperplane scores; {forest_pins()} sparse exact switch pins')
    print(f'{fair_threshold()} exact fair thresholds; {localized_biased_moments()} biased moment checks')
