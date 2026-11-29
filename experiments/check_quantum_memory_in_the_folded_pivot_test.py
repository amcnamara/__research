"""Exact matrix and literal controls for a quantum message preceding the pivot query."""

from collections import Counter
from fractions import Fraction as F
from itertools import permutations, product
from math import isqrt, prod
from random import Random


# Real Hermitian qubit matrices aI+xX+zZ. None of the order tests use floats.
zero = (0, 0, 0)
identity = (1, 0, 0)
axes = ((F(-3, 5), F(4, 5)), (F(-3, 5), F(-4, 5)), (F(1), F(0)))


def plus(x, y):
    return tuple(a + b for a, b in zip(x, y))


def times(c, x):
    return tuple(c * a for a in x)


def difference(x, y):
    return plus(x, times(-1, y))


def square(m):
    a, x, z = m
    return (a*a + x*x + z*z, 2*a*x, 2*a*z)


def bounded_above(m, n):
    a, x, z = difference(n, m)
    return a >= 0 and a*a >= x*x + z*z


def mean_in(state, m):
    a, x, z = m
    return a + state[0] * x + state[1] * z


def transform(values):
    length = len(values)
    work = list(values)
    step = 1
    while step < length:
        for start in range(0, length, 2*step):
            for i in range(start, start + step):
                u, v = work[i], work[i + step]
                work[i], work[i + step] = plus(u, v), difference(u, v)
        step *= 2
    return [times(F(1, length), v) for v in work]


def add_matrices(matrices):
    out = zero
    for m in matrices:
        out = plus(out, m)
    return out


def signs(mask, n):
    return [(-1)**((mask >> i) & 1) for i in range(n)]


def inner_kernel(f, fibers, e):
    return prod((-1)**s if (f >> x) & 1 else (1 - 2*e)**s
                for x, s in enumerate(fibers))


def matrix_decoder():
    rng = Random(61311)
    observables = [identity, (0, 1, 0), (0, 0, 1),
                   (F(1, 5), F(1, 5), F(3, 5)), *((0, *r) for r in axes)]
    cases = 0
    for num_labels in (2, 4):
        for _ in range(12):
            table = [times(rng.choice((-1, 1)), rng.choice(observables))
                     for f in range(1 << num_labels)]
            coeff = transform(table)
            budget = add_matrices(square(a) for a in coeff)
            assert bounded_above(budget, identity)
            assert budget == times(F(1, len(table)), add_matrices(square(a) for a in table))
            for e in (F(1, 8), F(1, 32)):
                effects, operators = [], []
                for _ in range(9):
                    # Odd subsets with nontrivial fibers of a ternary projection.
                    fibers = [rng.randrange(4) for x in range(num_labels)]
                    if sum(fibers) % 2 == 0:
                        fibers[0] += 1
                    image = sum(1 << x for x, count in enumerate(fibers) if count)
                    k = [inner_kernel(f, fibers, e) for f in range(len(table))]
                    spectrum = [m[0] for m in transform([(val, 0, 0) for val in k])]
                    allowed = [a for a in range(1, len(coeff)) if a & ~image == 0]
                    effect = add_matrices(square(coeff[a]) for a in allowed)
                    op = add_matrices(times(spectrum[a], coeff[a]) for a in allowed)
                    literal = times(F(1, len(table)),
                                    add_matrices(times(k[f], table[f]) for f in range(len(k))))
                    assert literal == plus(op, times(spectrum[0], coeff[0]))
                    assert bounded_above(square(op), effect) and bounded_above(effect, identity)
                    effects.append(effect)
                    operators.append(op)
                    cases += 1
                mixed = times(F(1, len(operators)), add_matrices(operators))
                effect = times(F(1, len(effects)), add_matrices(effects))
                assert bounded_above(square(mixed), effect)
                for r in axes:
                    assert mean_in(r, mixed)**2 <= mean_in(r, effect)
    return cases


def measurement(s):
    if len(set(s)) == 1:
        return times(s[0], identity)
    i = next(i for i, v in enumerate(s) if s.count(v) == 1)
    return times(s[i], (0, *axes[i]))


def quantum_advantage():
    # 15 variables, 25 proper positive rows, all degrees five.
    clauses = [(i, 5+j, 10+(i+j) % 5) for i, j in product(range(5), repeat=2)]
    assert len(set(clauses)) == 25 and set(Counter(v for row in clauses for v in row).values()) == {5}
    options = [row for row in clauses if 0 in row]
    rng = Random(182)
    labels = []
    folded_checks = 0
    tables = {}
    for i, (first, second) in enumerate(product(options, repeat=2)):
        outside = tuple(y + 15 for y in second)
        scope = tuple(sorted(first + outside))
        label = (0 if i < 8 else 1 if i < 16 else 2)
        word = ((label & 1) | 6) | ((((label >> 1) & 1) | 6) << 3)
        assert scope not in tables
        tables[scope] = word
        true = [y for y in range(64) if (y & 7) and (y >> 3)]
        domain = sum(1 << y for y in true)
        assert word in true
        labels.append((word & 1) + 2*((word >> 3) & 1))
        for _ in range(64):
            g = rng.getrandbits(64)
            for query in (g, ~g):
                full = query & domain
                address = min(full, domain ^ full)
                raw = (-1)**((address >> tables[scope]) & 1)
                actual = raw if address == full else -raw
                assert actual == (-1)**((query >> word) & 1)
                folded_checks += 1
    weights = [F(labels.count(i), 25) for i in range(3)]
    assert weights == [F(8, 25), F(8, 25), F(9, 25)]
    for e, endpoint in ((F(0), F(17, 25)), (F(1, 8), F(127, 200))):
        classical = [F(0)] * 8
        quantum = F(0)
        for f in range(16):
            s = signs(f, 3)
            response = [-e+(1-e)*v for v in s]
            quantum += sum(weights[i] * response[i] * mean_in(axes[i], measurement(s))
                           for i in range(3)) / 16
            for encoding in range(8):
                for bit in (0, 1):
                    bin_mean = sum((weights[i] * response[i] for i in range(3)
                                    if (encoding >> i & 1) == bit), F(0))
                    classical[encoding] += abs(bin_mean) / 16
        assert max(classical) == endpoint
        assert quantum == (1-e) * F(468, 625)
        assert quantum - max(classical) >= F(101, 5000)
    return folded_checks


def dense_code():
    states = []
    for x, z in product(range(2), repeat=2):
        word = [0] * 4
        for j in range(2):
            word[2*(j ^ x) + j] = (-1)**(j*z)
        states.append(word)
        marginal = [[sum(word[2*i + a] * word[2*i + b] for i in range(2))
                     for b in range(2)] for a in range(2)]
        assert marginal == [[1, 0], [0, 1]]
    assert [[sum(x*y for x, y in zip(a, b)) for b in states] for a in states] == [
        [2 * (i == j) for j in range(4)] for i in range(4)]
    return len(states)


def raw_rows(u):
    """Count complement pairs with the first raw query in its canonical half."""
    lists = [Counter() for f in range(4)]
    for r, missing in enumerate((7, 7, 6, 5, 4)):
        labels = [y for y in range(8) if y != missing]
        domain = sum(1 << y for y in labels)
        full = [sum(1 << y for i, y in enumerate(labels) if (g >> i) & 1) for g in range(128)]
        for f, rows in enumerate(lists):
            forced = sum(1 << i for i, y in enumerate(labels) if f >> (y >> u & 1) & 1)
            for mask in range(128):
                if mask & forced != forced:
                    continue
                weight = 8**forced.bit_count() * 7**(7 - mask.bit_count())
                for g in range(64):
                    second = full[g ^ mask]
                    address = min(second, domain ^ second)
                    rows[r, full[g], address, int(second != address)] += weight
    assert all(sum(rows.values()) == 5 * 64 * 8**7 for rows in lists)
    return lists


def clone_bank(address):
    return ((address * 43 + 5) ^ (address >> 2)) & 15


def index_laws(rows):
    by_bank = Counter()
    for (r, first, second, phase), weight in rows.items():
        by_bank[r, clone_bank(first), clone_bank(second), phase, first == second] += weight
    laws = []
    for i, j in product(range(4), repeat=2):
        law = Counter()
        for (r, first, second, phase, same_name), weight in by_bank.items():
            # For a collision before deletion use a coherent copy on that old name.
            second_index = i if same_name else j
            word = 2*(first >> i & 1) + ((second >> second_index & 1) ^ phase)
            law[r, word] += weight
            law[r, word ^ 3] += weight
        laws.append(law)
    return laws


def retained_pair(positive, negative):
    proper = [Counter({key: w for key, w in side.items() if key[1] != key[2]})
              for side in (positive, negative)]
    budget = min(sum(side.values()) for side in proper)
    for side in proper:
        remaining = budget
        for key in sorted(side):
            keep = min(remaining, side[key])
            if keep:
                side[key] = keep
            else:
                del side[key]
            remaining -= keep
        assert remaining == 0
    return proper, budget


def memory(r, s):
    # One joint quantum state, used for both rows.
    return (1, *axes[(r + 2*s + r*s) % 3])


def complete_word(first, second, inject=False):
    if inject:
        choices = [(first[4*i+j], second[4*k+l]) for i, j, k, l in permutations(range(4))]
    else:
        choices = [(sum(first, Counter()), sum(second, Counter()))]
    counts = Counter()
    for a, b in choices:
        for (r, x), p in a.items():
            for (s, y), q in b.items():
                counts[4*x+y, r, s] += p*q
    den = sum(counts.values())
    blocks = [zero] * 16
    for (word, r, s), mass in counts.items():
        blocks[word] = plus(blocks[word], times(F(mass, den), memory(r, s)))
    assert sum(x[0] for x in blocks) == 1
    return blocks


def norm_bounds(m):
    # m describes (aI+xX+zZ)/2. Enclose the trace norm by rational arithmetic.
    a, x, z = m
    radicand = F(x*x + z*z)
    scale = 2**38
    floor = isqrt(radicand.numerator * scale**2 // radicand.denominator)
    low = F(floor, scale)
    high = low if low*low == radicand else F(floor + 1, scale)
    return max(abs(a), low), max(abs(a), high)


def word_distance(blocks, index):
    reference = times(F(1, len(blocks)), add_matrices(blocks))
    return sum(norm_bounds(difference(m, reference))[index] for m in blocks) / 2


def hybrid_bound(first, second):
    first, second = sum(first, Counter()), sum(second, Counter())
    budget = F(0)
    for i, (one, other) in enumerate(((first, second), (second, first))):
        den = sum(one.values()) * sum(other.values())
        for s in range(5):
            fixed_mass = sum(other[s, w] for w in range(4))
            m = add_matrices(times(n * (-1)**w.bit_count(),
                                   memory(r, s) if i == 0 else memory(s, r))
                             for (r, w), n in one.items())
            budget += F(fixed_mass, 2*den) * norm_bounds(m)[0]
    return budget


def complete_printer():
    records = []
    numbers_of_types = 0
    for u in range(3):
        lists = raw_rows(u)
        numbers_of_types += sum(len(rows) for rows in lists)
        for pivot in range(2):
            original = lists[pivot], lists[3 ^ pivot]
            retained, kept = retained_pair(*original)
            pre = [index_laws(rows) for rows in original]
            full = complete_word(*pre)
            proper = distinct = full
            if kept:
                post = [index_laws(rows) for rows in retained]
                proper, distinct = complete_word(*post), complete_word(*post, True)
            assert add_matrices(proper) == add_matrices(distinct)
            records.append((kept, sum(original[0].values()), full, proper, distinct, hybrid_bound(*pre)))
    mass = sum(r[0] for r in records)
    removed = 1 - F(mass, sum(r[1] for r in records))
    mu = F(1, len(records))
    assert 0 < removed < 1
    delta0 = sum(mu * word_distance(r[2], 1) for r in records)
    assert delta0 < sum(mu * r[5] for r in records)
    joint_cost = F(0)
    for kept, orig, full, proper, distinct, hybrid in records:
        joint_cost += sum(norm_bounds(difference(times(mu, a), times(F(kept, mass), b)))[1]
                          for a, b in zip(full, proper)) / 2
    assert joint_cost < 3*removed
    # For d=2 and tau=1/10 the literal pair counts are k_v=2*kept.
    scale = 40*mass
    reps = [((scale + 2*r[0] - 1) // (2*r[0])) * (2*r[0])**2 if r[0] else 0 for r in records]
    assert all(F(w, sum(reps)) <= F(11, 10) * F(r[0], mass) for w, r in zip(reps, records))
    printed = sum(F(w, sum(reps)) * word_distance(r[4], 1) for w, r in zip(reps, records))
    assert printed < F(11, 10) * (delta0 + 6*removed) + 1 - F(24, 4**4)
    assert printed < F(29484, 10**9)
    assert any(r[3] != r[4] for r in records)
    return numbers_of_types, sum(r[0] > 0 for r in records), printed, removed


if __name__ == "__main__":
    types, pivots, tv, removed = complete_printer()
    print(f"{matrix_decoder()} operator inequalities, {quantum_advantage()} actual folded queries, "
          f"{dense_code()} orthogonal dense codes, {types} signed row-pair types, {pivots} pivots. "
          f"Certified printed distance at most {float(tv):.9f}, deleted fraction {float(removed):.9f}.")
