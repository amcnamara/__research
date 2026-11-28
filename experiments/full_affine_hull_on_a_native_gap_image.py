"""Exact finite checks for the guarded native SAT reduction. Run with Python 3."""

from itertools import combinations, product


def signs(size):
    return product((-1, 1), repeat=size)


def nae(values):
    return len(set(values)) > 1


def evaluate(literals, word):
    return tuple(word[abs(site) - 1] * (1 if site > 0 else -1) for site in literals)


def split_rows(literals, helpers):
    a, b, c, d, e, f = literals
    i, j, k = helpers
    return [(a, b, i), (-i, c, j), (-j, d, k), (-k, e, f)]


def chain_table():
    result = {}
    rows = split_rows(range(1, 7), range(7, 10))
    for inputs in signs(6):
        costs = {
            helper: sum(not nae(evaluate(row, inputs + helper)) for row in rows)
            for helper in signs(3)
        }
        assert min(costs.values()) == int(not nae(inputs))
        result[inputs] = [word for word, cost in costs.items() if cost == 0]
    return result


def guard_chains(sites, accepts, order_mixed=False):
    chains = []
    for rest in signs(5):
        forbidden = (1,) + rest
        assert accepts(forbidden) == accepts(tuple(-bit for bit in forbidden))
        if accepts(forbidden):
            continue
        order = list(range(6))
        if order_mixed:
            second = next(i for i in (1, 2) if forbidden[i] != forbidden[0])
            order[1], order[second] = order[second], order[1]
        chains.append(tuple(sites[i] * forbidden[i] for i in order))
    for word in signs(6):
        assignment = dict(zip(sites, word))
        failures = sum(
            not nae(assignment[abs(site)] * (1 if site > 0 else -1) for site in row)
            for row in chains
        )
        assert failures == int(not accepts(word))
    return chains


def compile_chains(source, edges):
    n = max(abs(site) for row in source for site in row)
    tag = [tuple(range(2 * n + 3 * i + 1, 2 * n + 3 * i + 4))
           for i in range(len(source))]
    chains = []
    for i, row in enumerate(source):
        for mode in (0, 1):
            data = tuple(abs(site) + mode * n for site in row)

            def accepts(word):
                signed = [word[3 + j] * (1 if site > 0 else -1) for j, site in enumerate(row)]
                return nae(word[:3]) != mode or nae(signed)

            chains.extend(guard_chains(tag[i] + data, accepts, order_mixed=bool(mode)))
    for i, j in edges:
        chains.extend(guard_chains(tag[i] + tag[j], lambda w: nae(w[:3]) == nae(w[3:])))
    return chains, 2 * n + 3 * len(source)


def bitword(word):
    return sum(1 << i for i, value in enumerate(word) if value > 0)


def rank(vectors):
    pivots = {}
    for vector in vectors:
        while vector:
            pivot = vector.bit_length() - 1
            if pivot not in pivots:
                pivots[pivot] = vector
                break
            vector ^= pivots[pivot]
    return len(pivots)


def equality_control(table):
    source = [(1, -2, 3), (1, -2, -3)]
    assert all((word[0] == word[1]) == all(nae(evaluate(row, word)) for row in source)
               for word in signs(3))
    chains, public = compile_chains(source, [(0, 1)])
    total = public + 3 * len(chains)
    rows = [row for i, chain in enumerate(chains)
            for row in split_rows(chain, range(public + 3 * i + 1, public + 3 * i + 4))]
    assert len({tuple(sorted(map(abs, row))) for row in rows}) == len(rows) == 112
    assert all(len(set(map(abs, row))) == 3 for row in rows)
    perfect = []
    flips = set()
    for word in signs(public):
        inputs = [evaluate(chain, word) for chain in chains]
        if any(not table[w] for w in inputs):
            continue
        full = list(word) + [x for w in inputs for x in table[w][0]]
        assert all(nae(evaluate(row, full)) for row in rows)
        perfect.append(bitword(full))
        for i, w in enumerate(inputs):
            if w[0] == w[1] or w[4] == w[5]:
                continue
            start = public + 3 * i
            for j in range(3):
                axis = 1 << (start + j)
                if axis in flips:
                    continue
                for helper in table[w]:
                    witness = full.copy()
                    witness[start:start + 3] = helper
                    assert all(nae(evaluate(row, witness)) for row in rows)
                    original = bitword(witness)
                    witness[start + j] *= -1
                    if all(nae(evaluate(row, witness)) for row in rows):
                        assert original ^ bitword(witness) == axis
                        flips.add(axis)
                        break
    dimension = rank([word ^ perfect[0] for word in perfect] + list(flips))
    assert (len(perfect), len(flips), dimension) == (1280, 84, total)
    print(f"Equality source: {len(perfect)} perfect public words, {len(flips)} helper flips, "
          f"affine dimension {dimension}/{total}, {len(rows)} proper rows.")


def unsat_control():
    source = [(1, 2 * b, 3 * c) for b, c in signs(2)]
    edges = list(combinations(range(4), 2))
    chains, _ = compile_chains(source, edges)
    losses = {w: [int(not nae(evaluate(row, w))) for row in source] for w in signs(3)}
    optimum = min(map(sum, losses.values()))
    best = len(chains)
    count = 0
    for modes in product((0, 1), repeat=4):
        cut = sum(modes[i] != modes[j] for i, j in edges)
        tags = tuple(bit for mode in modes for bit in ((1, -1, 1) if mode else (1, 1, 1)))
        for x, y in product(losses, repeat=2):
            work = sum(losses[(x, y)[mode]][i] for i, mode in enumerate(modes))
            actual = sum(not nae(evaluate(row, x + y + tags)) for row in chains)
            assert actual == work + cut
            assert sum(losses[(x, y)[sum(modes) > 2]]) <= actual
            best = min(best, actual)
            count += 1
    assert best == optimum == 1
    print(f"UNSAT source: {count} mode/data choices, source and compiled minima both {best}.")


if __name__ == "__main__":
    equality_control(chain_table())
    unsat_control()
