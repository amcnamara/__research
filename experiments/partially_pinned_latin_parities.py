"""Finite checks of partially pinned abelian Latin parity decoding."""
from itertools import combinations_with_replacement, product
from random import Random


def addition_table(moduli):
    elements = list(product(*(range(m) for m in moduli)))
    index = {v: j for j, v in enumerate(elements)}
    return [[index[tuple((a + b) % m for a, b, m in zip(x, y, moduli))]
             for y in elements] for x in elements]


def subtract_table(add):
    d = len(add)
    result = [[0] * d for _ in range(d)]
    for x, row in enumerate(add):
        for y, z in enumerate(row):
            result[z][x] = y
    return result


def fields(add, unknown):
    # Rows equate every pair sum to a single reference, including repeated indices.
    reference = {}
    for p, s in combinations_with_replacement(unknown, 2):
        z = add[p][s]
        if z in reference:
            q, r = reference[z]
            yield p, s, q, r
        else:
            reference[z] = (p, s)


def linear_fiber(width, equations):
    pivots = {}
    for mask, rhs in equations:
        while mask:
            lead = mask.bit_length() - 1
            if lead not in pivots:
                pivots[lead] = mask, rhs
                break
            old, value = pivots[lead]
            mask ^= old
            rhs ^= value
        if not mask and rhs:
            return
    # Enumerate with one partial word per stack depth.
    def extend(site, word):
        if site == width:
            yield word
        elif site in pivots:
            mask, rhs = pivots[site]
            bit = (word & mask).bit_count() % 2 ^ rhs
            yield from extend(site + 1, word | (bit << site))
        else:
            yield from extend(site + 1, word)
            yield from extend(site + 1, word | (1 << site))
    yield from extend(0, 0)


def majority(votes):
    values = list(votes)
    assert values
    return int(2 * sum(values) > len(values))


def candidates(add, received, pins):
    d = len(add)
    sub = subtract_table(add)
    pa, pb, pc = pins
    free_c = [z for z in range(d) if z not in pc]
    free_a = [i for i in range(d) if i not in pa]
    free_b = [j for j in range(d) if j not in pb]

    if 4 * len(free_c) >= d:
        local = {z: 1 << j for j, z in enumerate(free_c)}
        equations = []
        for p, s, q, r in fields(add, free_c):
            dx, dy = sub[q][p], sub[r][p]
            votes = []
            for i in range(d):
                j = sub[p][i]
                i1, j1 = add[i][dx], add[j][dy]
                votes.append(received[i][j] ^ received[i1][j] ^
                             received[i][j1] ^ received[i1][j1])
            equations.append((local[p] ^ local[s] ^ local[q] ^ local[r], majority(votes)))
        for word in linear_fiber(len(free_c), equations):
            c = [pc[z] if z in pc else int(bool(word & local[z])) for z in range(d)]
            for anchor in range(2 if free_a else 1):
                a = dict(pa)
                if free_a:
                    i0 = free_a[0]
                    approx = [received[i0][j] ^ anchor ^ c[add[i0][j]] for j in range(d)]
                    for i in free_a:
                        a[i] = majority(received[i][j] ^ approx[j] ^ c[add[i][j]] for j in range(d))
                b = dict(pb)
                for j in free_b:
                    b[j] = majority(received[i][j] ^ a[i] ^ c[add[i][j]] for i in range(d))
                yield tuple(a[i] for i in range(d)), tuple(b[j] for j in range(d)), tuple(c)
        return

    def complete(free, fixed, row):
        if not free:
            return [dict(fixed)]
        anchor = free[0]
        relative = {}
        for i in free:
            eligible = [j for j in range(d) if add[anchor][j] in pc and add[i][j] in pc]
            relative[i] = majority(row(anchor, j) ^ row(i, j) ^ pc[add[anchor][j]] ^ pc[add[i][j]]
                                   for j in eligible)
        return [dict(fixed) | {i: x ^ sign for i, x in relative.items()} for sign in range(2)]

    rows = complete(free_a, pa, lambda i, j: received[i][j])
    cols = complete(free_b, pb, lambda i, j: received[j][i])
    for a, b in product(rows, cols):
        c = dict(pc)
        for z in free_c:
            c[z] = majority(received[i][sub[z][i]] ^ a[i] ^ b[sub[z][i]] for i in range(d))
        yield tuple(a[i] for i in range(d)), tuple(b[j] for j in range(d)), tuple(c[z] for z in range(d))


def freiman_control():
    checked, maximum_dim = 0, 0
    for moduli in [(8,), (4, 2), (2, 2, 2)]:
        add = addition_table(moduli)
        for mask in range(1, 1 << 8):
            u = [i for i in range(8) if mask >> i & 1]
            local = {v: 1 << j for j, v in enumerate(u)}
            eq = [(local[p] ^ local[s] ^ local[q] ^ local[r], 0) for p, s, q, r in fields(add, u)]
            answer = set(linear_fiber(len(u), eq))
            expected = set()
            for w in range(1 << len(u)):
                sums = {(add[p][q], bool(w & local[p]) ^ bool(w & local[q])) for p in u for q in u}
                if len(sums) == len({s for s, _ in sums}):
                    expected.add(w)
                checked += 1
            assert expected == answer
            r = len(answer).bit_length() - 1
            assert 1 << (r * len(u)) <= (8 + len(u)) ** (8 + len(u))
            maximum_dim = max(maximum_dim, r)
    return checked, maximum_dim


def decode_control():
    rng = Random(311249)
    cases = 0
    for moduli, free_size in [((17,), 5), ((17,), 4), ((2, 2, 2, 2), 4),
                              ((4, 4), 3), ((9,), 0), ((9,), 9)]:
        add = addition_table(moduli)
        d = len(add)
        for trial in range(12):
            hidden = tuple(tuple(rng.randrange(2) for _ in range(d)) for _ in range(3))
            a, b, c = hidden
            free_c = set(rng.sample(range(d), free_size))
            free_a = set(rng.sample(range(1, d), d // 2)) if trial % 4 != 0 else set()
            free_b = set(rng.sample(range(1, d), d // 2)) if trial % 4 != 1 else set()
            pins = [{j: values[j] for j in range(d) if j not in free}
                    for values, free in zip(hidden, (free_a, free_b, free_c))]
            errors = set()
            if free_size < d:
                z0 = next(z for z in range(d) if z not in free_c)
                errors.update((i, j) for i in range(d) for j in range(d) if add[i][j] == z0)
            if d == 17:
                errors.update((i, j) for i in range(d) for j in range(d) if i == 0 or j == 0)
                assert all((0, j) in errors and (j, 0) in errors for j in range(d))
            else:
                # Add adversarial edits while respecting the unmarked line promise only.
                counts = [[0] * d for _ in range(3)]
                for i, j in errors:
                    for layer, site in enumerate((i, j, add[i][j])):
                        counts[layer][site] += 1
                cells = [(i, j) for i in range(d) for j in range(d)]
                rng.shuffle(cells)
                for i, j in cells:
                    sites = (i, j, add[i][j])
                    if (i, j) in errors or any(site not in pins[layer] and 8 * (counts[layer][site] + 1) >= d
                                               for layer, site in enumerate(sites)):
                        continue
                    errors.add((i, j))
                    for layer, site in enumerate(sites):
                        counts[layer][site] += 1
            for layer, free in enumerate((free_a, free_b, free_c)):
                for site in free:
                    assert 8 * sum((i, j, add[i][j])[layer] == site for i, j in errors) < d
            observed = [[a[i] ^ b[j] ^ c[add[i][j]] ^ int((i, j) in errors)
                         for j in range(d)] for i in range(d)]
            assert hidden in set(candidates(add, observed, pins))
            cases += 1
    return cases


if __name__ == '__main__':
    assignments, dimension = freiman_control()
    print(f'{assignments} binary functions on 765 nonempty subsets; maximum measured dimension {dimension}')
    print(f'{decode_control()} planted adversarial tables decoded')
