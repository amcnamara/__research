"""Exact local determinant, signed traversal, and sequential NAE rounding controls."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
from math import isqrt, prod

from contextual_plane_relaxation import (
    BITS3, I4, add, compiled_rows, mul, observable, scale, square_contexts, trace,
)


def det3(g):
    a, b, c = g[0]
    d, e, f = g[1]
    h, i, j = g[2]
    return a*(e*j-f*i) - b*(d*j-f*h) + c*(d*i-e*h)


def check_simplex():
    sign_words = ((1, 1, -1), (1, -1, 1), (-1, 1, 1))
    checks = 0
    for i in range(13):
        for j in range(13-i):
            p = tuple(Fraction(k, 12) for k in (i, j, 12-i-j))
            g = [[sum(q*s[r]*s[c] for q, s in zip(p, sign_words)) for c in range(3)]
                 for r in range(3)]
            assert det3(g) == 16*prod(p)
            assert tuple((1+g[a][b])/2 for a, b in combinations(range(3), 2)) == p
            checks += 1
    return checks


def check_traversal():
    # Two classes of four unit vectors, with nonzero rational cross inner product.
    axes = ((Fraction(1), Fraction(0)), (Fraction(3, 5), Fraction(4, 5)))
    clause_count = witness_count = 0
    for gauge in product((1, -1), repeat=8):
        vectors = [scale(gauge[i], axes[i//4]) for i in range(8)]
        adjacency = [[] for _ in gauge]
        clauses = []
        for i in range(8):
            j, k = 4*(i//4) + (i+1) % 4, (i+4) % 8
            signs = (1, -gauge[i]*gauge[j], (-1)**i)
            clauses.append(((i, j, k), signs))
            signed = [scale(s, vectors[v]) for v, s in zip((i, j, k), signs)]
            g = [[sum(u*v for u, v in zip(a, b)) for b in signed] for a in signed]
            assert det3(g) == 0
            pairs = list(combinations(range(3), 2))
            assert sum((1+g[a][b])/2 for a, b in pairs) == 1
            opposite = [(a, b) for a, b in pairs if g[a][b] == -1]
            assert len(opposite) == 1
            a, b = opposite[0]
            u, v = (i, j, k)[a], (i, j, k)[b]
            offset = -signs[a]*signs[b]
            adjacency[u].append((v, offset))
            adjacency[v].append((u, offset))
            clause_count += 1
        components = {}
        orientations = {}
        n_components = 0
        for root in range(8):
            if root in components:
                continue
            components[root] = n_components
            n_components += 1
            orientations[root] = 1
            stack = [root]
            while stack:
                u = stack.pop()
                for v, sign in adjacency[u]:
                    if v in components:
                        assert components[v] == components[u] and orientations[v] == sign*orientations[u]
                    else:
                        components[v] = components[u]
                        orientations[v] = sign*orientations[u]
                        stack.append(v)
        assert n_components == 2
        for roots in product((1, -1), repeat=n_components):
            word = [orientations[v]*roots[components[v]] for v in range(8)]
            assert all(len({word[v]*s for v, s in zip(ports, signs)}) > 1
                       for ports, signs in clauses)
            witness_count += 1
    return clause_count, witness_count


def measured_observables():
    contexts = square_contexts()
    projectors = contexts[0][3]
    # Take the first NAE of the last prefix clause of an actual guarded OR6.
    # Its literals are negated h3, negated square bit 1, and its private NAE bit.
    rows = [compiled_rows((0, 0, 0, *(1-b for b in w)))[6] for w in BITS3]
    literal_signs = (-1, -1, 1)
    matrices = []
    for p, sign in enumerate(literal_signs):
        scaled = observable(projectors, [t[p] for t in rows])
        assert all(x % 4 == 0 for x in scaled)
        matrices.append(tuple(sign*x//4 for x in scaled))  # Stored as 2A.
    matrices.extend(scale(2, a) for a in contexts[1][2][:2])  # IZ and ZI.
    assert all(mul(a, a) == scale(4, I4) for a in matrices)
    return matrices, literal_signs


def outcome_traces(order, matrices):
    # The maximally mixed state is I/4 and Q=2I±2A is four times the projector.
    # At each outcome keep the unnormalized integer numerator Q rho Q.
    states = {(): I4}
    for vertex in order:
        branches = {}
        for sign in (-1, 1):
            q = add(scale(2, I4), scale(sign, matrices[vertex]))
            for prefix, state in states.items():
                branches[(*prefix, sign)] = mul(mul(q, state), q)
        states = branches
    masses = {outcome: trace(state) for outcome, state in states.items()}
    assert min(masses.values()) >= 0 and sum(masses.values()) == 4*16**len(order)
    return masses


def pair_prediction(order, i, j, matrices):
    current = matrices[order[j]]
    denominator = 2
    for vertex in reversed(order[i+1:j]):
        a = matrices[vertex]
        current = add(scale(4, current), mul(mul(a, current), a))
        denominator *= 8
    return Fraction(trace(mul(matrices[order[i]], current)), 8*denominator)


def hs_commutator_lower(a, b):
    # Matrices are 2A, 2B. Rounding DOWN still certifies the claimed upper
    # bound when the measured error passes the resulting stronger finite test.
    comm = add(mul(a, b), scale(-1, mul(b, a)))
    norm_squared = Fraction(sum(x*x for x in comm), 64)
    precision = 4096
    return Fraction(isqrt(int(norm_squared * precision**2)), precision)


def check_measurement_orders():
    matrices, signs = measured_observables()
    positions = range(len(matrices))
    commutators = [[hs_commutator_lower(a, b) for b in matrices] for a in matrices]
    trace_pairs = [[Fraction(trace(mul(a, b)), 16) for b in matrices] for a in matrices]
    native_pairs = list(combinations(range(3), 2))
    assert 1 + sum(signs[a]*signs[b]*trace_pairs[a][b] for a, b in native_pairs) == 0
    losses = {}
    pairs_checked = outcomes_checked = 0
    for order in permutations(positions):
        masses = outcome_traces(order, matrices)
        total = sum(masses.values())
        outcomes_checked += len(masses)
        predicted = {}
        disturbance = Fraction(0)
        for i, j in combinations(positions, 2):
            a, b = order[i], order[j]
            observed = Fraction(sum(m*out[i]*out[j] for out, m in masses.items()), total)
            assert observed == pair_prediction(order, i, j, matrices)
            skipped = order[i+1:j]
            right_sum = sum(commutators[k][b] for k in skipped)
            left_sum = sum(commutators[k][a] for k in skipped)
            assert 2*abs(observed-trace_pairs[a][b]) <= min(left_sum, right_sum)
            predicted[min(a,b), max(a,b)] = observed
            if a < 3 and b < 3:
                disturbance += right_sum
            pairs_checked += 1
        direct = Fraction(sum(m for out, m in masses.items() if len({
            signs[v]*out[order.index(v)] for v in range(3)}) == 1), total)
        assert direct == (1 + sum(signs[a]*signs[b]*predicted[a,b] for a,b in native_pairs))/4
        assert direct <= disturbance/8
        losses[order] = direct
    assert losses[0, 1, 2, 3, 4] == 0
    assert losses[0, 1, 3, 4, 2] == Fraction(1, 4)
    assert Counter(losses.values()) == {0: 54, Fraction(1, 8): 52, Fraction(1, 4): 14}
    return len(losses), outcomes_checked, pairs_checked, max(losses.values())


if __name__ == "__main__":
    print("Rational simplex determinants:", check_simplex())
    print("Selected rank-two clauses and recovered words:", *check_traversal())
    print("Measurement orders, outcome traces, pair formulas, maximum NAE loss:",
          *check_measurement_orders())
