"""Exact exterior-power, Fock-state, and conditional covariance controls."""

from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import prod


N = 3
M = 2 * N
ZERO = (Q(0), Q(0))


def phase(z, k):
    x, y = z
    return ((x, y), (-y, x), (-x, -y), (y, -x))[k % 4]


def add(z, w):
    return z[0] + w[0], z[1] + w[1]


def scale(z, c):
    return z[0] * c, z[1] * c


def majorana_action(word, indices):
    """Apply gamma_{indices[0]} ... gamma_{indices[-1]} to a basis word."""
    k = 0
    for index in reversed(indices):
        j, odd = divmod(index, 2)
        k += 2 * (word & ((1 << j)-1)).bit_count()
        if odd:
            k += 1 + 2 * ((word >> j) & 1)
        word ^= 1 << j
    return word, k


def apply_rotation(state, gate):
    p, q, c, s = gate
    assert p < q and c*c+s*s == 1
    result = [scale(z, c) for z in state]
    for j, z in enumerate(state):
        target, exponent = majorana_action(j, (p, q))
        result[target] = add(result[target], scale(phase(z, exponent), s))
    return result


def fock_moment(state, indices):
    """Expectation of (-i)^(d/2) times an ordered Majorana product."""
    total = ZERO
    for j, z in enumerate(state):
        target, exponent = majorana_action(j, indices)
        a, b = state[target]
        c, d = phase(z, exponent-len(indices)//2)
        total = add(total, (a*c+b*d, a*d-b*c))
    assert total[1] == 0
    return total[0]


def multiply(a, b):
    return [[sum(x*y for x, y in zip(row, col)) for col in zip(*b)] for row in a]


def eye(n):
    return [[Q(i == j) for j in range(n)] for i in range(n)]


def rotation(gate):
    p, q, c, s = gate
    result = eye(M)
    result[p][p] = result[q][q] = c*c-s*s
    result[p][q], result[q][p] = 2*c*s, -2*c*s
    return result


def minor(matrix, rows, cols):
    total = 0
    for perm in permutations(cols):
        inversions = sum(a > b for a, b in combinations(perm, 2))
        total += (-1)**inversions * prod(matrix[i][j] for i, j in zip(rows, perm))
    return total


def exterior(matrix, subsets):
    return [[minor(matrix, rows, cols) for cols in subsets] for rows in subsets]


def conjugate_covariance(cov, j, sign):
    a, b = 2*j, 2*j+1
    denominator = 1 + sign*cov[a][b]
    assert denominator > 0
    other = [v for v in range(M) if v not in (a, b)]
    result = [[Q(0)]*M for _ in range(M)]
    result[a][b], result[b][a] = sign, -sign
    for p, q in combinations(other, 2):
        correction = sign*(cov[a][q]*cov[b][p] - cov[a][p]*cov[b][q])
        result[p][q] = cov[p][q] + correction/denominator
        result[q][p] = -result[p][q]
    return result


def pfaffian(cov, ordered):
    if not ordered:
        return Q(1)
    return sum((-1)**(j-1)*cov[ordered[0]][col] *
               pfaffian(cov, ordered[1:j]+ordered[j+1:])
               for j, col in enumerate(ordered[1:], 1))


def build_cov(moments):
    cov = [[Q(0)]*M for _ in range(M)]
    for p, q in combinations(range(M), 2):
        cov[p][q] = moments[p, q]
        cov[q][p] = -moments[p, q]
    return cov


def spin(word, j):
    return 1 - 2*((word >> j) & 1)


CLAUSES = [(1, 2, 3), (1, -2, 3), (1, 2, -3)]


def loss(word):
    total = 0
    for clause in CLAUSES:
        a, b, c = [spin(word, abs(lit)-1)*(1 if lit > 0 else -1) for lit in clause]
        total += a == b == c
    return Q(total, len(CLAUSES))


def covariance_loss(cov):
    terms = []
    for clause in CLAUSES:
        pairs = 0
        for first, second in combinations(clause, 2):
            i, j = abs(first)-1, abs(second)-1
            pairs += (1 if first*second > 0 else -1)*pfaffian(cov, (2*i, 2*i+1, 2*j, 2*j+1))
        terms.append((1+pairs)/4)
    return sum(terms) / len(terms)


def conditioned(state, cov):
    masses = {word: x*x+y*y for word, (x,y) in enumerate(state)}
    count = 0
    for ordering in permutations(range(N)):
        def descend(weights, current, depth):
            nonlocal count
            total = sum(weights.values())
            true_loss = sum(loss(word)*w for word, w in weights.items())/total
            assert covariance_loss(current) == true_loss
            count += 1
            if depth == N:
                return
            v = ordering[depth]
            for sign in (-1, 1):
                branch = {word:w for word, w in weights.items() if spin(word,v) == sign}
                probability = (1 + sign*current[2*v][2*v+1])/2
                assert probability == sum(branch.values())/total
                if probability:
                    descend(branch, conjugate_covariance(current, v, sign), depth+1)
        descend(masses, cov, 0)
    return count


def run_fock(state, gates):
    for gate in gates:
        state = apply_rotation(state, gate)
    return state


def run_majoranas(gates):
    result = eye(M)
    for gate in gates:
        result = multiply(rotation(gate), result)
    return result


def probabilities(state):
    weights = [x*x+y*y for x, y in state]
    mass = sum(weights)
    return [w/mass for w in weights]


def unit_lipschitz_scores():
    # Integral 1-Lipschitz functions on the three-cube, fixing F(000)=0.
    values = [0] * (1 << N)
    def extend(word):
        if word == len(values):
            yield tuple(values)
            return
        predecessors = [values[word ^ (1 << j)] for j in range(N) if (word >> j) & 1]
        for level in range(max(predecessors)-1, min(predecessors)+2):
            values[word] = level
            yield from extend(word+1)
    return list(extend(1))


def propagated_control_bounds():
    small = (0, 2, Q(99,101), Q(20,101))
    other = (3, 5, Q(63,65), Q(16,65))
    suffix = ((2, 3, Q(3,5), Q(4,5)), (1, 4, Q(5,13), Q(-12,13)),
              (0, 3, Q(8,17), Q(15,17)), (2, 5, Q(7,25), Q(-24,25)))
    base = ((0, 5, Q(3,5), Q(4,5)),)
    phases = tuple((2*j, 2*j+1, Q(0), Q(1)) for j in range(N))
    # Each pi SO plane contributes -I on its two Majoranas; the full
    # product lifts to total fermion parity, including on coherent inputs.
    assert run_majoranas(phases) == [[-x for x in row] for row in eye(M)]
    scores = unit_lipschitz_scores()
    trials = 0
    nonzero = 0
    same_law = 0
    general = [(Q(1+((2*w)%5)), Q((w%3)-1)) for w in range(1 << N)]
    fixed = [ZERO]*(1 << N)
    fixed[0] = (Q(1), Q(0))
    for changes in ((small,), (other,), (small, other)):
        single_particle = [run_majoranas(base+g+suffix) for g in ((), changes)]
        diff = [[x-y for x,y in zip(row,col)] for row,col in zip(*single_particle)]
        gram = multiply(diff, list(zip(*diff)))
        eig = [4*s*s for (_, _, _, s) in changes for _ in range(2)]
        # Newton power sums identify all M singular values after the common
        # rotations, including the implicit zero singular values.
        power = eye(M)
        for k in range(1, M+1):
            power = multiply(power,gram)
            assert sum(power[i][i] for i in range(M)) == sum(t**k for t in eig)
        half_trace_norm = sum(2*abs(gate[3]) for gate in changes)
        for state in (general, fixed):
            first = probabilities(run_fock(state,base+suffix))
            second = probabilities(run_fock(state,base+changes+suffix))
            # Insert parity at the changed control, before the global suffix.
            assert second == probabilities(run_fock(state,base+changes+phases+suffix))
            same_law += 1
            delta = [a-b for a,b in zip(first,second)]
            for score in scores:
                difference = abs(sum(d*f for d,f in zip(delta,score)))
                assert difference <= half_trace_norm
                nonzero += difference > 0
                trials += 1
    # No slack is possible in the one-plane prefactor for all states and
    # 1-Lipschitz diagonal scores. This unnormalized rational state attains it.
    _, _, c, s = small
    sharp = [ZERO]*(1 << N)
    sharp[0], sharp[3] = (c, Q(0)), (1-s, Q(0))
    initial, rotated = probabilities(sharp), probabilities(run_fock(sharp, (small,)))
    gain = sum(w.bit_count()*(rotated[w]-initial[w]) for w in range(1 << N))
    assert gain == 2*s and nonzero
    return trials, same_law, gain


def main():
    A = (0, 2, Q(3,5), Q(4,5))
    B = (3, 4, Q(5,13), Q(12,13))
    C = (1, 5, Q(8,17), Q(15,17))
    phase_gate = (2, 3, Q(3,5), Q(-4,5))
    base = [ZERO]*(2**N)
    base[1] = (Q(1),Q(0))
    # Each random step chooses a short two-gate circuit; follow three such
    # steps by a different deterministic gate to test multiplication order.
    choices = ((Q(2,3), (A, B)), (Q(1,3), (phase_gate, C)))
    bases = {d: list(combinations(range(M),d)) for d in (2,4)}
    initial = {d: [[fock_moment(base, indices)] for indices in sets] for d, sets in bases.items()}

    predicted = {}
    for d, sets in bases.items():
        branches = [(w, exterior(run_majoranas(gates), sets)) for w,gates in choices]
        channel = [[sum(w*a[i][j] for w,a in branches) for j in range(len(sets))]
                   for i in range(len(sets))]
        square = multiply(channel, channel)
        cube = multiply(channel, square)
        predicted[d] = multiply(exterior(rotation(C), sets), multiply(cube, initial[d]))

    raw = {indices:Q(0) for sets in bases.values() for indices in sets}
    checks = 0
    costs = []
    mixture_score = Q(0)
    for branches in product(choices, repeat=3):
        branch_weight = prod(w for w,_ in branches)
        gates = tuple(gate for _,gs in branches for gate in gs)+(C,)
        state = run_fock(base, gates)
        assert sum(x*x+y*y for x,y in state) == 1
        moments = {indices:fock_moment(state, indices) for indices in raw}
        cov = build_cov(moments)
        for indices, value in moments.items():
            raw[indices] += branch_weight*value
            assert pfaffian(cov, indices) == value
        all_indices = tuple(range(M))
        assert pfaffian(cov, all_indices) == fock_moment(state, all_indices)
        full_rotation = run_majoranas(gates)
        for indices in bases[2]:
            value = sum(minor(full_rotation, indices, cols)*entry[0]
                        for cols,entry in zip(bases[2],initial[2]) if entry[0])
            assert value == moments[indices]
        costs.append(covariance_loss(cov))
        mixture_score += branch_weight*costs[-1]
        checks += conditioned(state, cov)
    for d, sets in bases.items():
        assert [raw[key] for key in sets] == [v[0] for v in predicted[d]]
    assert min(costs) < mixture_score < max(costs)
    # The mixture is generally non-Gaussian; its covariance alone need
    # not give the fourth moments of the copy selected for extraction.
    aggregate = build_cov(raw)
    assert any(pfaffian(aggregate, indices) != raw[indices] for indices in bases[4])
    print(f"8 seven-gate branches; {len(raw)} exact mixed exterior moments")
    print(f"{checks} positive conditional Gaussian prefix losses; normalization and zero branches checked")
    trials, parity, gain = propagated_control_bounds()
    print(f"{trials} Lipschitz-score comparisons after a common suffix; "
          f"{parity} parity-equivalent laws; sharp one-plane gain {gain}")


if __name__ == "__main__":
    main()
