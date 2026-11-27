"""Exact checks of bosonic scaffold normalization, parity gaps, and finite penalties."""

from fractions import Fraction as F
from itertools import combinations, product
from math import factorial, prod

from source_ground_certificates import is_psd


def occupations(n, total):
    if n == 1:
        yield (total,)
        return
    for first in range(total + 1):
        for tail in occupations(n - 1, total - first):
            yield (first,) + tail


def multiplicity(state):
    return factorial(sum(state)) // prod(factorial(v) for v in state)


def dirichlet(walk, states):
    weights = [multiplicity(state) for state in states]
    index = {state: i for i, state in enumerate(states)}
    energy = [[F(0)] * len(states) for _ in states]
    moves = 0
    for a, state in enumerate(states):
        for i, count in enumerate(state):
            for j, p in enumerate(walk[i]):
                if i == j or not p or count < 2:
                    continue
                after = list(state)
                after[i] -= 2
                after[j] += 2
                b = index[tuple(after)]
                rate = p * count * (count - 1)
                coefficient = weights[a] * rate
                energy[a][a] += coefficient
                energy[a][b] -= coefficient
                # The symmetric occupation-basis off-diagonal after conjugation.
                reverse = p * after[j] * (after[j] - 1)
                assert coefficient == weights[b] * reverse
                assert rate * reverse == p*p*count*(count-1)*(state[j]+1)*(state[j]+2)
                moves += 1
    assert all(sum(row) == 0 for row in energy)
    return energy, weights, moves


def complete(n):
    return [[F(1, n)] * n for _ in range(n)]


def parity_controls():
    walks = [(complete(n), F(1)) for n in range(2, 5)]
    walks += [([[F(3, 4), F(1, 4), 0],
                [F(1, 4), F(1, 2), F(1, 4)],
                [0, F(1, 4), F(3, 4)]], F(1, 4))]
    cycle = [[F(1, 2) if i == j else F(1, 4) if (i-j) % 4 in (1, 3) else F(0)
              for j in range(4)] for i in range(4)]
    walks.append((cycle, F(1, 2)))
    sectors = moves = tight = 0
    for walk, gap in walks:
        n = len(walk)
        for t in range(2, 9):
            by_parity = {}
            for occ in occupations(n, t):
                by_parity.setdefault(tuple(v % 2 for v in occ), []).append(occ)
            for parity, states in by_parity.items():
                energy, weights, n_moves = dirichlet(walk, states)
                mean_field, _, _ = dirichlet(complete(n), states)
                total_weight = sum(weights)
                centered = [[int(i == j)*w - F(w*v, total_weight)
                             for j, v in enumerate(weights)] for i, w in enumerate(weights)]
                # Exact graph-to-complete comparison and the mean-field bound.
                assert is_psd([[x - gap*y for x, y in zip(row, other)]
                               for row, other in zip(energy, mean_field)])
                assert is_psd([[x - 2*y for x, y in zip(row, other)]
                               for row, other in zip(mean_field, centered)])
                if t == 2 and not any(parity):
                    indices = [state.index(2) for state in states]
                    assert all(energy[i][j] == 2*(int(i == j) - walk[u][v])
                               for i, u in enumerate(indices) for j, v in enumerate(indices))
                    tight += 1
                moves += n_moves
                sectors += 1
    return sectors, moves, tight


def add_pair_form(matrix, index, n, t, edge, other, weight):
    # Coordinates are the common amplitudes of ordered tuples of each count.
    i, j, s = edge
    k, l, z = other
    for tail in occupations(n, t-2):
        row = {}
        for x, a in ((i, 1), (j, -s)):
            for y, b in ((k, 1), (l, -z)):
                occ = list(tail)
                occ[x] += 1
                occ[y] += 1
                pos = index[tuple(occ)]
                row[pos] = row.get(pos, 0) + a*b
        factor = weight * F(multiplicity(tail), 4)
        for u, a in row.items():
            for v, b in row.items():
                matrix[u][v] += factor*a*b


def finite_controls():
    n = 3
    b = F(n*n, 4)
    certified = elements = 0
    for t in (4, 5, 6):
        states = list(occupations(n, t))
        dim = len(states)
        index = {state: i for i, state in enumerate(states)}
        weights = [multiplicity(state) for state in states]
        scaffold = [[F(0)] * dim for _ in states]
        delta = F(1, n*t*(t-1))
        for i, j in product(range(n), repeat=2):
            if i != j:
                add_pair_form(scaffold, index, n, t, (i,j,1), (i,j,-1), F(1,n*n))
        # Check every parity block in physical units, independently from the forms.
        by_parity = {}
        for occ in states:
            by_parity.setdefault(tuple(v % 2 for v in occ), []).append(occ)
        for group in by_parity.values():
            energy, _, _ = dirichlet(complete(n), group)
            for i, u in enumerate(group):
                for j, v in enumerate(group):
                    assert scaffold[index[u]][index[v]] == energy[i][j] * delta / 2
        assert all(scaffold[i][j] == 0 for i in range(dim) for j in range(dim)
                   if any((a-z)%2 for a,z in zip(states[i], states[j])))
        eta_t = 3 * F(1, 3) ** t
        eta_prev = 3 * F(1, 3) ** (t - 2)
        lower = (1 - eta_prev) / (1 + eta_t)
        upper = (1 + eta_prev) / (1 - eta_t)
        for seam in (-1, 1):
            # A fixed compatibility requirement uses the same signed edge on both poles.
            edges = [(0,1,1), (1,2,1), (2,0,seam)]
            native = [[F(0)] * dim for _ in states]
            for e in edges:
                add_pair_form(native, index, n, t, e, e, b / len(edges))
            words = [(1,) + tail for tail in product((-1,1), repeat=n-1)]
            vector = [[prod(w[i] ** v for i,v in enumerate(occ)) for occ in states] for w in words]
            costs = [F(sum(w[i] != s*w[j] for i,j,s in edges), len(edges)) for w in words]
            frame_energy = [[sum(x*native[i][j]*y for i,x in enumerate(row) for j,y in enumerate(col)) /
                             n**t for col in vector] for row in vector]
            gram = [[F(sum(x*y for x,y in zip(u,v)),n)**t for v in words] for u in words]
            for i, u in enumerate(words):
                for j, v in enumerate(words):
                    common = sum((u[x] != s*u[y]) and (v[x] != s*v[y]) for x,y,s in edges)
                    overlap = F(sum(x*y for x,y in zip(u,v)),n)
                    assert frame_energy[i][j] == F(common, len(edges)) * overlap ** (t-2)
                    elements += 1
            assert is_psd([[frame_energy[i][j] - (1-eta_prev)*costs[i]*int(i==j)
                            for j in range(len(words))] for i in range(len(words))])
            assert is_psd([[(1+eta_prev)*costs[i]*int(i==j) - frame_energy[i][j]
                            for j in range(len(words))] for i in range(len(words))])
            assert is_psd([[gram[i][j] - (1-eta_t)*int(i==j) for j in range(len(words))]
                           for i in range(len(words))])
            assert is_psd([[(1+eta_t)*int(i==j) - gram[i][j] for j in range(len(words))]
                           for i in range(len(words))])
            assert lower > 0 and upper > 1
            compatible = [row for row,c in zip(vector,costs) if c == 0]
            assert len(compatible) == int(seam == 1)
            for multiple in (1, 4):
                penalty = multiple * b / delta
                full = [[penalty*scaffold[i][j] + native[i][j] for j in range(dim)]
                        for i in range(dim)]
                for row in compatible:
                    assert all(sum(a*z for a,z in zip(f,row)) == 0 for f in full)
                # At L0=b or 4b the square root of b/L0 is rational.
                l0 = multiple * b
                sqrt_ratio = F(1) if multiple == 1 else F(1, 2)
                kappa = lower * min(c for c in costs if c)
                threshold = kappa / ((1+sqrt_ratio)**2 + kappa/l0)
                witness_projector = [[sum(F(weights[i]*row[i]*weights[j]*row[j], n**t)
                                          for row in compatible) for j in range(dim)]
                                     for i in range(dim)]
                shifted = [[full[i][j] - threshold*(weights[i]*int(i==j)-witness_projector[i][j])
                            for j in range(dim)] for i in range(dim)]
                assert is_psd(shifted)
                certified += 1
    return certified, elements


def finite_evolution_controls():
    from cmath import exp
    from math import cos, sin, sqrt

    # A mixing positive perturbation B=(1,2)(1,2)^T/5 above a one-dimensional
    # flat space. Its exact two-level propagator exposes both error mechanisms.
    comparisons = 0
    for l0 in (4, 16, 64, 256):
        a, off, d = 0.2, 0.4, l0 + 0.8
        center, half = (d + a) / 2, (d - a) / 2
        omega = sqrt(half*half + off*off)
        beta = 1 / (l0 - 1)
        spectral_leak = sqrt((1 - half/omega) / 2)
        assert 0 < spectral_leak <= beta
        for time in (0.01, 0.15, 1.0, 5.0, 11.0, 57.0):
            phase = exp(-1j * center * time)
            retained = phase * (cos(omega * time) + 1j * half/omega * sin(omega * time))
            leaked = abs(off * sin(omega * time)/omega)
            assert abs(abs(retained)**2 + leaked**2 - 1) < 1e-12
            assert leaked <= 2 * beta
            assert abs(retained - exp(-1j*a*time)) <= 2*time*beta
            comparisons += 1
    return comparisons


if __name__ == "__main__":
    print("parity sectors, directed moves, sharp two-register identities:", parity_controls())
    print("finite-penalty YES/NO gap certificates, word-frame entries:", finite_controls())
    print("finite-penalty mixing propagators:", finite_evolution_controls())
