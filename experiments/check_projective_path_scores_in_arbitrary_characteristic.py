"""Literal NAE path contractions and exact projective extinction tests over small fields."""

from collections import Counter
from fractions import Fraction
from itertools import product
from random import Random

from characteristic_independent_nae_path_certificate import normal_space_certificate
from listing_live_walsh_modes_of_a_signed_pfaffian import ADD as ADD9, MUL as MUL9
from pinned_gate_sign_cnf import zero_pad_rows
from typical_projective_scores_of_three_cnf import bounded_occurrence_core, ternary_padded_formula


class TestField:
    def __init__(self, q):
        self.q = q
        self.points = [(1, z) for z in range(q)] + [(0, 1)]
        if q == 9:
            self.add, self.mul = ADD9, MUL9
        else:
            self.add = [[(a+b) % q for b in range(q)] for a in range(q)]
            self.mul = [[a*b % q for b in range(q)] for a in range(q)]
        self.inverses = [0] + [self.mul[a].index(1) for a in range(1, q)]

    def total(self, values):
        answer = 0
        for value in values:
            answer = self.add[answer][value]
        return answer

    def normalized(self, vector):
        pivot = next((a for a in vector if a), 0)
        return tuple(self.mul[self.inverses[pivot]][a] for a in vector)

    def weight(self, word, points):
        value = 1
        for i, pair in enumerate(points):
            value = self.mul[value][pair[(word >> i) & 1]]
        return value


def path_rows(n):
    return [tuple(sign*(i+j) for j in range(3)) for i in range(1, n-1) for sign in (1, -1)]


def satisfied(rows, word):
    return all(any((word >> (abs(a)-1)) & 1 == (a > 0) for a in row) for row in rows)


def step(field, state, point):
    a, b = point
    A, B, C, D = state
    return (field.mul[a][C], field.mul[b][field.add[A][C]],
            field.mul[a][field.add[B][D]], field.mul[b][B])


def literal_step(field, state, point):
    """Read the two proper clauses on three named bits, including their endpoint order."""
    output = [0]*4
    for first, middle, last in product((0, 1), repeat=3):
        if satisfied(((1, 2, 3), (-1, -2, -3)), first | (middle << 1) | (last << 2)):
            entry = field.mul[state[2*first+middle]][point[last]]
            key = 2*middle+last
            output[key] = field.add[output[key]][entry]
    return tuple(output)


def path_state(field, points):
    result = tuple(field.mul[x][y] for x in points[0] for y in points[1])
    for point in points[2:]:
        result = step(field, result, point)
    return result


def complete_paths(field, longest):
    checked = 0
    for n in range(3, longest+1):
        rows = path_rows(n)
        slices = [[] for _ in range(4)]
        for word in range(1 << n):
            if satisfied(rows, word):
                penultimate, last = (word >> (n-2)) & 1, word >> (n-1)
                slices[2*penultimate+last].append(word)
        for points in product(field.points, repeat=n):
            expected = tuple(field.total(field.weight(word, points) for word in words) for words in slices)
            assert path_state(field, points) == expected
            checked += 1
    return checked


def kernel_controls(field):
    q, K = field.q, field.q+1
    zero = (0, 0, 0, 0)
    states = [zero] + [(0,)*i+(1,)+tail for i in range(4) for tail in product(range(q), repeat=3-i)]
    index = {v: i for i,v in enumerate(states)}
    edges = []
    for state in states:
        neighbors = []
        for point in field.points:
            image = literal_step(field, state, point)
            assert image == step(field, state, point)
            neighbors.append(index[field.normalized(image)])
        edges.append(neighbors)

    # Start backwards at the two last-step kernels or the terminal zero-sum
    # hyperplane, each restricted to live states. Everything here counts actual paths.
    target = (
        [int(bool(i) and edges[i][0] == 0) for i in range(len(states))],
        [int(bool(i) and edges[i][-1] == 0) for i in range(len(states))],
        [int(bool(i) and field.total(v) == 0) for i,v in enumerate(states)],
    )
    for i, successors in enumerate(edges[1:], 1):
        assert successors.count(0) == target[0][i] + target[1][i]
    # After only four preparatory calls the same uniform cubic estimate
    # fails. This starting state runs through three lines, each with q live
    # choices, before two prescribed pins kill it on exactly the fifth call.
    minus_one = field.add[1].index(0)
    delayed = (1, 0, minus_one, 1)
    for line in ((minus_one,0,1,0), (1,0,0,0), (0,1,0,0)):
        old = index[field.normalized(delayed)]
        assert Counter(edges[old]) == Counter({0: 1, index[field.normalized(line)]: q})
        delayed = line
    old = index[delayed]
    assert sum(target[0][j]+target[1][j] for j in edges[old]) == 1
    tables, _ = normal_space_certificate(3 if q == 9 else q)
    bounds = 0
    backwards = []
    for event, coefficients in zip(target, tables, strict=True):
        values = event
        for depth, polynomial in enumerate(coefficients, 1):
            values = [sum(values[j] for j in successors) for successors in edges]
            upper = sum(c*K**(depth-power) for power,c in enumerate(polynomial))
            assert max(values) <= upper
            bounds += len(states)
        backwards.append(values)
    fresh_six = max(x+y for x,y in zip(backwards[0], backwards[1]))
    live_terminal_two = max(backwards[2])
    assert fresh_six <= 130*K**3
    # The unconditioned terminal after two steps is a nonzero 2x2 form
    # for every nonzero starting vector. Live cancellations form a subset.
    for i, (A, B, C, D) in enumerate(states[1:], 1):
        matrix = (field.add[B][D], field.total((B,C,D)), field.total((A,B,C)), field.add[A][C])
        assert any(matrix)
        a, b, c, d = matrix
        rank_one = field.mul[a][d] == field.mul[b][c]
        assert backwards[2][i] <= (2*K-1 if rank_one else K)
    assert live_terminal_two == backwards[2][index[(1,0,0,1)]] == 2*K-1

    # Forward from actual first-two-site activities. Distinguish a new zero
    # vector from cancellation of the sum of a nonzero terminal vector.
    initial = Counter(index[field.normalized(path_state(field, (x,y)))]
                      for x,y in product(field.points, repeat=2))
    current = [initial[i] for i in range(len(states))]
    for n in range(3, 33):
        killed = sum(weight*(target[0][i]+target[1][i]) for i,weight in enumerate(current))
        updated = [0]*len(states)
        for i, mass in enumerate(current):
            for j in edges[i]:
                updated[j] += mass
        assert sum(updated) == K**n and updated[0] == K*current[0] + killed
        cancelled = sum(weight*flag for weight,flag in zip(updated,target[2]))
        if n >= 8:
            assert killed*K**3 <= 130*K**n
        if n >= 4:
            assert cancelled*K <= 6*K**n
        # Every disjoint consecutive triple can kill by either constant pinning.
        assert Fraction(sum(updated[1:])-cancelled, K**n) <= Fraction(K**3-2, K**3)**(n//3)
        current = updated
    return bounds, len(states)*K, Fraction(fresh_six, K**6), Fraction(live_terminal_two, K**2)


def printed_words(n, rows):
    """Seven forbidden corners force all three names to zero. Enumerate every other name."""
    corners = {}
    for row in rows:
        scope = tuple(sorted(abs(a) for a in row))
        assert len(scope) == len(set(scope)) == 3
        corners.setdefault(scope, set()).add(tuple(int(-x in row) for x in scope))
    forced = set()
    for scope, rejected in corners.items():
        if all(corner in rejected for corner in product(range(2), repeat=3) if any(corner)):
            forced.update(scope)
    free = [x for x in range(n) if x+1 not in forced]
    words = []
    for mask in range(1 << len(free)):
        word = sum(((mask >> j) & 1) << x for j,x in enumerate(free))
        failed = sum(not any((word >> (abs(a)-1)) & 1 == (a > 0) for a in row) for row in rows)
        if not failed:
            words.append(word)
    return words, (1 << len(free))*len(rows)


def joined_scores():
    rng = Random(801764)
    fixtures = [(3, ((1, -2, 3),), 1), (3, ((1, 2, 3),(-1, -2, -3)), 2)]
    for n, rows in ((3, ((1, 2, -3),)), (4, ((-1, 2, 3),(1, -2, -4)))):
        printed, size, port = bounded_occurrence_core(rows, n)
        assert len(printed_words(size, printed)[0]) == sum(satisfied(rows, w) for w in range(1 << n))
        fixtures.append((size, printed, port))
    # A connected proper contradiction, with a spare degree-seven join name.
    negative = tuple(row for i in (1, 4, 7) for row in zero_pad_rows((i,i+1,i+2))) + ((1,4,7),)
    fixtures.append((9, negative, 2))
    row_comparisons = score_comparisons = 0
    product_sizes = []
    for n, core, join in fixtures:
        core_words, charge = printed_words(n, core)
        row_comparisons += charge
        length = 5
        total = n+length+3
        grown = ternary_padded_formula(core, n, total, join)
        degree = Counter(abs(a) for row in grown for a in row)
        assert len(degree) == total and max(degree.values()) <= 8
        connected = {join}
        for _ in range(total):
            for row in grown:
                scope = {abs(a) for a in row}
                if connected & scope:
                    connected |= scope
        assert len(connected) == total
        path_words = [x for x in range(1 << length) if satisfied(path_rows(length), x)]
        whole_words, charge = printed_words(total, grown)
        row_comparisons += charge
        assert set(whole_words) == {c | (v << n) for c in core_words for v in path_words}
        product_sizes.append(len(whole_words))
        for q in (3, 5, 7, 9):
            field = TestField(q)
            samples = [[(1,1)]*total]
            if whole_words:
                samples.append([((1,0),(0,1))[(whole_words[-1] >> i)&1] for i in range(total)])
            samples.extend([rng.choice(field.points) for _ in range(total)] for _ in range(24))
            samples.extend([rng.choice(field.points[:-1]) for _ in range(total)] for _ in range(24))
            for points in samples:
                full_score = field.total(field.weight(word, points) for word in whole_words)
                core_score = field.total(field.weight(word, points[:n]) for word in core_words)
                path_score = field.total(path_state(field, points[n:-3]))
                value = field.mul[core_score][path_score]
                for z,_ in points[-3:]:
                    value = field.mul[value][z]
                assert value == full_score
                score_comparisons += 1
    return score_comparisons, row_comparisons, product_sizes


if __name__ == "__main__":
    for q, longest in ((2,6), (3,6), (5,5), (7,4), (9,4), (11,3)):
        field = TestField(q)
        path_count = complete_paths(field, longest)
        checks, transitions, killed, terminal = kernel_controls(field)
        print(f"q={q}: {path_count} complete path assignments, {transitions} literal transitions, "
              f"{checks} start/depth bounds, worst six-step fresh kill {killed}, "
              f"worst two-step live cancellation {terminal}", flush=True)
    print("joined complete scores, literal row/word pairs and witness counts:", joined_scores())
