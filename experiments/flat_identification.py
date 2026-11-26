"""Compare matched-flat recovery and cycle-component moment spans with complete search."""
from itertools import combinations, product
from functools import lru_cache
from random import Random


def parity(x):
    return x.bit_count() % 2


def feasible(matrix, word):
    return all(not (word & (1 << i)) or not parity(row & word)
               for i, row in enumerate(matrix))


def affine_basis(matrix):
    n = len(matrix)
    remaining = set(range(n))
    directions = []
    while remaining:
        zero_diagonal = next((i for i in remaining if not matrix[i] & (1 << i)), None)
        if zero_diagonal is not None:
            cycle = (zero_diagonal,)
        else:
            cycle = None
            for start in remaining:
                paths = [(start,)]
                seen = {start}
                for path in paths:
                    last = path[-1]
                    for j in remaining:
                        if j == last or not matrix[last] & (1 << j):
                            continue
                        if j == start and (cycle is None or len(path) < len(cycle)):
                            cycle = path
                        if j not in seen:
                            seen.add(j)
                            paths.append(path + (j,))
        if cycle is None:
            break
        directions.append(sum(1 << i for i in cycle))
        remaining.remove(cycle[0])
    return directions


def monomials(n, degree):
    return [sum(1 << i for i in support)
            for size in range(min(degree, n) + 1)
            for support in combinations(range(n), size)]


def moment_basis(words, coordinates):
    pivots = {}
    witnesses = []
    for word in words:
        value = sum(1 << j for j, mask in enumerate(coordinates) if word & mask == mask)
        while value:
            lead = value.bit_length()
            if lead not in pivots:
                pivots[lead] = value
                witnesses.append(word)
                break
            value ^= pivots[lead]
    return witnesses


def sink_component(matrix, sites):
    reachable = {i: {j for j in sites if matrix[i] & (1 << j)} | {i} for i in sites}
    for k in sites:
        for i in sites:
            if k in reachable[i]:
                reachable[i].update(reachable[k])
    return min(reachable.values(), key=len)


def gf2_solve(rows, values):
    transformed = [(row << 1) | bit for row, bit in zip(rows, values)]
    n = len(rows)
    for j in range(n):
        index = next((i for i in range(j, n) if transformed[i] & (2 << j)), None)
        if index is None:
            return None
        transformed[j], transformed[index] = transformed[index], transformed[j]
        for i in range(n):
            if i != j and transformed[i] & (2 << j):
                transformed[i] ^= transformed[j]
    return sum((row & 1) << i for i, row in enumerate(transformed))


def affine_section(matrix, block):
    rows = [sum(((matrix[i] >> j) & 1) << k for k, j in enumerate(block))
            for i in block]
    toggles = [0] * len(block)
    for i in range(len(block)):
        if gf2_solve(rows[:i+1], [0] * (i+1)) is None:
            rows[i] ^= 1 << i
            toggles[i] = 1

    def extend(tail):
        values = [t ^ parity(matrix[i] & tail) for i, t in zip(block, toggles)]
        local = gf2_solve(rows, values)
        assert local is not None
        return tail | sum(((local >> j) & 1) << i for j, i in enumerate(block))
    return extend


def component_span(matrix, sites, tails, coordinates):
    sites = set(sites)
    while sites:
        block = sorted(sink_component(matrix, sites))
        if len(block) == 1:
            i = block[0]
            trials = list(tails)
            for tail in tails:
                word = tail | (1 << i)
                if not parity(word & matrix[i]):
                    trials.append(word)
        else:
            extend = affine_section(matrix, block)
            trials = [extend(tail) for tail in tails]
            for j in block:
                trials.extend(component_span(matrix, set(block) - {j}, tails, coordinates))
        tails = moment_basis(trials, coordinates)
        sites.difference_update(block)
    return tails


def section_span(matrix, degree):
    """Memoize spaces of operators, keeping an actual affine map at each pivot."""
    n = len(matrix)
    coords = monomials(n, degree)
    index = {mask: i for i, mask in enumerate(coords)}
    identity = tuple(1 << i for i in range(n))
    const = 1 << n

    @lru_cache(None)
    def operator(section):
        polynomial = {0: {0}}
        result = 1
        for row_index, mask in enumerate(coords[1:], 1):
            bit = mask & -mask
            terms = section[bit.bit_length()-1]
            factors = [1 << i for i in range(n) if terms & (1 << i)]
            if terms & const:
                factors.append(0)
            row = set()
            for a in polynomial[mask ^ bit]:
                for b in factors:
                    monomial = a | b
                    if monomial in row:
                        row.remove(monomial)
                    else:
                        row.add(monomial)
            polynomial[mask] = row
            result |= sum(1 << index[x] for x in row) << (len(coords) * row_index)
        return result

    def reduce_sections(sections):
        pivots = {}
        basis = []
        for section in sections:
            value = operator(section)
            while value:
                lead = value.bit_length()
                if lead not in pivots:
                    pivots[lead] = value
                    basis.append(section)
                    break
                value ^= pivots[lead]
        return basis

    def compose(first, second):
        result = []
        for row in second:
            form = row & const
            for i in range(n):
                if row & (1 << i):
                    form ^= first[i]
            result.append(form)
        return tuple(result)

    def join(sites, current):
        sites = set(sites)
        while sites:
            component = tuple(sorted(sink_component(matrix, sites)))
            local = family(component)
            current = reduce_sections(compose(a, b) for a in current for b in local)
            sites.difference_update(component)
        return current

    @lru_cache(None)
    def family(component):
        evaluate = affine_section(matrix, component)
        base = evaluate(0)
        outside = set(range(n)) - set(component)
        full = list(identity)
        for i in component:
            form = const if base & (1 << i) else 0
            for j in outside:
                if (evaluate(1 << j) ^ base) & (1 << i):
                    form |= 1 << j
            full[i] = form
        candidates = [tuple(full)]
        for j in component:
            zero = list(identity)
            zero[j] = 0
            candidates.extend(join(set(component) - {j}, [tuple(zero)]))
        return reduce_sections(candidates)

    full_family = join(range(n), [identity])
    return [sum(int(bool(row & const)) << i for i, row in enumerate(f)) for f in full_family]


def main():
    four = (3, 15, 6, 3)
    omissions = [z for z in range(1, 16) if feasible(four, z ^ 15)]
    assert omissions == [7, 9, 12, 15] and all(parity(z & 7) for z in omissions)
    for half in range(1, 4):
        n, size = 4 * half + 1, 2 * half
        graph = []
        for i in range(n):
            row = (1 << i) | (1 << ((i + 1) % n))
            if i < size:
                row |= sum(1 << (i - d) for d in range(1, 2 * (i // 2) + 1))
            graph.append(row)
        p = (1 << n) - (1 << size)
        assert [x for x in range(1 << n) if parity(p & x) and feasible(graph, x)] == [(1 << n)-1]
    rng = Random(1819)
    matrices = list(product(range(8), repeat=3))
    matrices.extend(tuple(rng.randrange(1 << n) for _ in range(n))
                    for n in (4, 5, 6) for _ in range(24))
    for _ in range(6):
        # Three cyclic components with a dense set of edges to earlier components.
        matrix = []
        for component in range(3):
            start = 3 * component
            for j in range(3):
                matrix.append((1 << (start + (j+1)%3)) | (rng.randrange(2) << (start+j))
                              | rng.randrange(1 << start))
        matrices.append(tuple(matrix))
    affine_count = 0
    span_count = 0
    operator_count = 0
    for matrix in matrices:
        n = len(matrix)
        solutions = [y for y in range(1 << n) if feasible(matrix, y)]
        directions = affine_basis(matrix)
        assert all(feasible(matrix, y) for y in directions)
        span = {0}
        for v in directions:
            span |= {w ^ v for w in span}
        if len(moment_basis(solutions, monomials(n, 1))) == len(solutions).bit_length():
            if len(solutions) & (len(solutions)-1) == 0:
                assert span == set(solutions)
                affine_count += 1
        for degree in (1, 2):
            coords = monomials(n, degree)
            actual = component_span(matrix, range(n), [0], coords)
            assert all(feasible(matrix, y) for y in actual)
            assert len(actual) == len(moment_basis(solutions, coords))
            span_count += 1
            if n <= 4:
                operators = section_span(matrix, degree)
                assert all(feasible(matrix, y) for y in operators)
                assert len(operators) == len(actual)
                operator_count += 1
    print(f"{affine_count} complete affine-basis recoveries and {span_count} exact moment spans passed")
    print(f"{operator_count} memoized operator-span comparisons passed")


if __name__ == "__main__":
    main()
