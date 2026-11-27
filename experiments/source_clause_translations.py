"""Exact raw-clause controls for centered signed symmetries and orbit splitting."""
from collections import Counter, deque
from itertools import permutations, product
from random import Random


def parity(word):
    return word.bit_count() & 1


def objective(clauses):
    """Return the integer Walsh coefficients of eight times the raw loss."""
    coefficients = Counter()
    for sites, forbidden in clauses:
        assert len(set(sites)) == 3
        for local in range(8):
            mask = sum(1 << site for i, site in enumerate(sites) if (local >> i) & 1)
            coefficients[mask] += (-1) ** parity(local & forbidden)
    return {s: v for s, v in coefficients.items() if v}


def raw(clauses, word):
    return sum(sum(((word >> site) & 1) << i for i, site in enumerate(sites)) == forbidden
               for sites, forbidden in clauses)


def permute(mask, mapping):
    result = 0
    while mask:
        bit = mask & -mask
        mask ^= bit
        result |= 1 << mapping[bit.bit_length() - 1]
    return result


def compose(after, before):
    return tuple(after[i] for i in before)


def inverse(mapping):
    result = list(mapping)
    for i, value in enumerate(mapping):
        result[value] = i
    return tuple(result)


class Equations:
    def __init__(self, pivots=None):
        self.pivots = {} if pivots is None else pivots.copy()

    def reduce(self, mask, rhs):
        while mask:
            pivot = mask.bit_length() - 1
            if pivot not in self.pivots:
                break
            row, value = self.pivots[pivot]
            mask ^= row
            rhs ^= value
        return mask, rhs

    def add(self, mask, rhs):
        mask, rhs = self.reduce(mask, rhs)
        if mask:
            self.pivots[mask.bit_length() - 1] = mask, rhs
        return bool(mask) or rhs == 0

    def word(self):
        x = 0
        for pivot in sorted(self.pivots):
            mask, rhs = self.pivots[pivot]
            x |= (rhs ^ parity(x & mask)) << pivot
        return x


def centered_minimum(coefficients, generators):
    """Build all center equations, then branch on the attainable orbit parities."""
    system = Equations()
    masks = set(coefficients) - {0}
    moves = {s: [] for s in masks}
    for generator in generators:
        for s in masks:
            t = permute(s, generator)
            if abs(coefficients.get(t, 0)) != abs(coefficients[s]):
                return None
            if not system.add(s ^ t, int(coefficients[s] * coefficients[t] < 0)):
                return None
            moves[s].append(t)

    grouped = []
    unseen = masks.copy()
    while unseen:
        rep = min(unseen)
        unseen.remove(rep)
        pending = [rep]
        orbit = 0
        while pending:
            s = pending.pop()
            orbit += 1
            for t in moves[s]:
                if t in unseen:
                    unseen.remove(t)
                    pending.append(t)
        grouped.append((rep, orbit * coefficients[rep]))

    def best(i, assigned, value):
        if i == len(grouped):
            return value, assigned.word()
        s, weight = grouped[i]
        mask, offset = assigned.reduce(s, 0)
        if mask == 0:
            return best(i + 1, assigned, value + weight * (-1) ** offset)
        candidates = []
        for bit in range(2):
            child = Equations(assigned.pivots)
            assert child.add(s, bit)
            candidates.append(best(i + 1, child, value + weight * (-1) ** bit))
        return min(candidates)

    value, word = best(0, system, coefficients.get(0, 0))
    assert value % 8 == 0
    return value // 8, word, len(grouped)


def state_stabilizer(generators, actions):
    """Project the stabilizer of state zero from the free generator action."""
    n = len(generators[0])
    identity = tuple(range(n))
    actions = list(actions)
    letters = list(zip(generators, actions)) + [(inverse(g), inverse(a)) for g, a in zip(generators, actions)]
    paths = {0: identity}
    pending = deque([0])
    while pending:
        i = pending.popleft()
        for g, a in letters:
            if a[i] not in paths:
                paths[a[i]] = compose(g, paths[i])
                pending.append(a[i])
    reverse_paths = {i: inverse(p) for i, p in paths.items()}
    output = set()
    for i, p in paths.items():
        for g, a in letters:
            h = compose(reverse_paths[a[i]], compose(g, p))
            if h != identity:
                output.add(h)
    return tuple(sorted(output))


def small_index_minimum(coefficients, generators, states):
    alternatives = list(permutations(range(states)))
    best = None
    tested = set()
    for action in product(alternatives, repeat=len(generators)):
        subgroup = state_stabilizer(generators, action)
        if subgroup not in tested:
            tested.add(subgroup)
            result = centered_minimum(coefficients, subgroup)
            if result is not None and (best is None or result[:2] < best[:2]):
                best = result
    return best


def torus(side, gauge):
    old = side ** 2

    def cell(i, j):
        return (i % side) * side + j % side

    clauses = []

    def add(sites, forbidden):
        switch = sum(((gauge >> site) & 1) << k for k, site in enumerate(sites))
        clauses.extend((sites, b ^ switch) for b in forbidden)

    for i, j in product(range(side), repeat=2):
        origin, east, north, diagonal = cell(i, j), cell(i + 1, j), cell(i, j + 1), cell(i + 1, j + 1)
        forbidden = [v for v in range(8) if v.bit_count() != 1]
        add((origin, east, north), forbidden)
        add((east, north, diagonal), forbidden)
        add((origin, east, old + origin), (3, 7))
    shifts = []
    for di, dj in ((1, 0), (0, 1)):
        shifts.append(tuple(block * old + cell(i + di, j + dj)
                            for block in range(2) for i, j in product(range(side), repeat=2)))
    return clauses, tuple(shifts)


def all_word_checks():
    rng = Random(18)
    checks = 0
    for _ in range(18):
        n = 5
        clauses = [(tuple(rng.sample(range(n), 3)), rng.randrange(8)) for _ in range(12)]
        c = objective(clauses)
        # With no group action the quotient includes every word.
        best = centered_minimum(c, [])
        assert best[0] == min(raw(clauses, x) for x in range(1 << n))
        for x in range(1 << n):
            assert sum(v * (-1) ** parity(x & s) for s, v in c.items()) == 8 * raw(clauses, x)
            checks += 1
    # The raw multiset fails to transport, while its actual energy does:
    # two forbidden tables express x0=x1=1 independent of distinct padders.
    clauses = [((0, 1, 2), 3), ((0, 1, 2), 7), ((0, 2, 3), 3), ((0, 2, 3), 7)]
    g = (0, 2, 1, 3)
    c = objective(clauses)
    assert Counter(frozenset(s) for s, _ in clauses) != Counter(frozenset(g[i] for i in s) for s, _ in clauses)
    for x in range(16):
        assert raw(clauses, x) == raw(clauses, permute(x, g))
    assert centered_minimum(c, [g])[0] == 0
    return checks


def corrupted_torus_checks():
    side = 6
    n = side ** 2
    rng = Random(9001)
    gauge = rng.getrandbits(2 * n)
    clean, generators = torus(side, gauge)
    cases = []
    cases.append((clean + [clean[0]], 1, 0))
    # Force an incorrect inferred polarity at site zero, with a valid ternary.
    corner = (((gauge >> 0) & 1) ^ 0) | (int((gauge >> 1) & 1) << 1)
    cases.append((clean + [((0, 1, 2), corner)] * 12, 12, 0))
    for j in range(12):
        deleted, added = 2*j, 3*j
        remaining = rng.sample(clean, len(clean) - deleted)
        extra = [(tuple(rng.sample(range(2*n), 3)), rng.randrange(8)) for _ in range(added)]
        cases.append((remaining + extra, added, deleted))
    largest_polarity_error = 0
    for clauses, added, deleted in cases:
        c = objective(clauses)
        estimate = sum(1 << i for i in range(n) if c.get(1 << i, 0) > 0)
        errors = (estimate ^ gauge) & ((1 << n) - 1)
        largest_polarity_error = max(largest_polarity_error, errors.bit_count())
        assert errors.bit_count() <= 3 * (added + deleted) // 10
        candidates = [estimate ^ sum(1 << (i * side + j) for i, j in product(range(side), repeat=2)
                                     if (i - j) % 3 == color) for color in range(3)]
        assert min(raw(clauses, w) for w in candidates) <= 8 * (3 * (added + deleted) // 10) + added
    assert largest_polarity_error >= 1
    c = objective(cases[0][0])
    marked = [s for s, value in c.items() if s.bit_count() == 3 and abs(value) != 3]
    assert len(marked) == 1
    for di, dj in product(range(side), repeat=2):
        if di or dj:
            mapping = tuple(block*n + ((i + di) % side)*side + (j + dj) % side
                            for block in range(2) for i, j in product(range(side), repeat=2))
            assert permute(marked[0], mapping) != marked[0]
    return len(cases), largest_polarity_error


def main():
    edits, errors = corrupted_torus_checks()
    print(f"{edits} edited tori passed, largest observed singleton orientation error {errors}")
    assert all_word_checks() == 576
    for side in (3, 6):
        old = side ** 2
        gauge = Random(side + 913).getrandbits(2 * old)
        clauses, generators = torus(side, gauge)
        c = objective(clauses)
        assert all(c.get(1 << i) for i in range(old))
        assert all(s < (1 << old) for s in c)
        optimum = [small_index_minimum(c, generators, u) for u in (1, 2, 3)]
        for result in optimum:
            assert result is not None and raw(clauses, result[1]) == result[0]
        assert optimum[0][0] == 2 * old and optimum[0][2] == 6
        assert optimum[1][0] > 0 and optimum[2][0] == 0
        if side == 3:
            assert sum(raw(clauses, w) == 0 for w in range(1 << old)) == 3
        print(f"{side}x{side} torus: {2*old} variables, {len(clauses)} clauses, minimum at indices 1/2/3: "
              f"{[r[0] for r in optimum]}, {old} invisible switches")
    print("576 direct raw/Walsh comparisons, 18 exhaustive optimum comparisons, and loss-only symmetry passed.")


if __name__ == "__main__":
    main()
