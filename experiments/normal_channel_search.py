"""Check the projected-channel and normal-plane algorithms for complementary support."""

from collections import deque
from itertools import combinations, product
from random import Random

from quadratic_pair_dichotomy import image, parity, rank, solve_columns


def value(form, z):
    mask, const = form
    return parity(mask & z) ^ const


def relation(z, first, second):
    return bool(z) != bool(first or second)


def local_sections(shift, private, selfmask):
    sides = [[z for z in range(8)
              if relation(z, shift ^ parity(z & private), s ^ parity(z & selfmask))]
             for s in (0, 1)]
    left, right = sides
    assert left and right and len(left) % 2 == len(right) % 2
    edges = [(a, right[-1]) for a in left[:-1]] + [(left[-1], b) for b in right[:-1]]
    if len(left) % 2:
        edges.append((left[-1], right[-1]))
    return sides, edges


def tagged_parity(sites, checks):
    # Off the exceptional sites the selected delta functions fix every bit to 0.
    n = len(sites)
    max_size = len(checks) if any(d for _, d, _ in sites) else len(checks) // 2
    count = 0
    for size in range(min(n, max_size)+1):
        for subset in combinations(range(n), size):
            for local in product(range(8), repeat=size):
                z = sum(v << (3*i) for i, v in zip(subset, local))
                if any(value(check, z) for check in checks):
                    continue
                if all(not (s ^ parity(d & v)) and not value(row, z)
                       for i, v in zip(subset, local) for s, d, row in [sites[i]]):
                    count ^= 1
    return count


def descend(sites, checks):
    if not sites:
        assert not any(b for _, b in checks)
        return 0
    u, d, (row, const) = sites[0]
    external = row >> 3
    _, edges = local_sections(u, d, row & 7)
    for zero, one in edges:
        delta = zero ^ one

        def substitute(form):
            mask, bit = form
            swap = parity(mask & delta)
            return ((mask >> 3) ^ (external if swap else 0),
                    bit ^ parity(mask & zero) ^ (const & swap))

        remaining = [(s, private, substitute(form)) for s, private, form in sites[1:]]
        tags = [substitute(form) for form in checks]
        if tagged_parity(remaining, tags):
            rest = descend(remaining, tags)
            word = one if value((external, const), rest) else zero
            return (rest << 3) | word
    raise AssertionError('odd tagged fiber had no odd section')


def channel_search(first, private, second):
    # first includes its supplied private part, second can be entirely dense.
    shared = [mask ^ (d << (3*i)) for i, ((mask, _), d) in enumerate(zip(first, private))]
    basis = []
    for row in shared:
        if rank(basis + [row]) > len(basis):
            basis.append(row)
    expressions = [solve_columns(basis, row) for row in shared]
    for guess in range(1 << len(basis)):
        tags = [(m, guess >> j & 1) for j, m in enumerate(basis)]
        sites = [(b ^ parity(guess & expr), d, row)
                 for (_, b), expr, d, row in zip(first, expressions, private, second)]
        if tagged_parity(sites, tags):
            z = descend(sites, tags)
            assert all(relation(z >> (3*i) & 7, value(a, z), value(b, z))
                       for i, (a, b) in enumerate(zip(first, second)))
            return z
    raise AssertionError('all guesses even')


def plane_selection(cols):
    """Linear/partition matroid intersection with two slots per site."""
    selected = set()
    ground = set(range(len(cols)))

    def linear(items):
        return rank([cols[i] for i in items]) == len(items)

    def quota(items):
        return all(sum(i in items for i in range(j, j+3)) <= 2
                   for j in range(0, len(cols), 3))

    while True:
        outside = ground - selected
        previous = {i: None for i in outside if linear(selected | {i})}
        queue = deque(previous)
        end = None
        while queue:
            i = queue.popleft()
            if i in outside and quota(selected | {i}):
                end = i
                break
            neighbors = ([j for j in selected if quota((selected - {j}) | {i})]
                         if i in outside else
                         [j for j in outside if linear((selected - {i}) | {j})])
            for j in neighbors:
                if j not in previous:
                    previous[j] = i
                    queue.append(j)
        if end is None:
            return sorted(selected)
        while end is not None:
            selected.symmetric_difference_update([end])
            end = previous[end]
        assert linear(selected) and quota(selected)


def check_local():
    for shift, private, selfmask in product(range(2), range(8), range(8)):
        sides, edges = local_sections(shift, private, selfmask)
        for s, allowed in enumerate(sides):
            for z in range(8):
                assert sum(edge[s] == z for edge in edges) % 2 == (z in allowed)
    return 128


def check_parity(rng):
    count = 0
    for n in range(1, 4):
        for k in range(4):
            for _ in range(8):
                sites = [(rng.randrange(2), rng.randrange(8),
                          (rng.getrandbits(3*n), rng.randrange(2))) for _ in range(n)]
                checks = [(rng.getrandbits(3*n), rng.randrange(2)) for _ in range(k)]
                words = [z for z in range(1 << (3*n))
                         if all(relation(z >> (3*i) & 7,
                                         u ^ parity(d & (z >> (3*i))), value(row, z))
                                for i, (u, d, row) in enumerate(sites))
                         and not any(value(check, z) for check in checks)]
                assert tagged_parity(sites, checks) == len(words) % 2
                if len(words) % 2:
                    assert descend(sites, checks) in words
                count += 1
    return count


def check_channel(rng):
    count = 0
    for n in (2, 4, 6):
        for k in (0, 1, 2):
            for _ in range(5):
                channels = [rng.getrandbits(3*n) for _ in range(k)]
                private = [rng.randrange(8) for _ in range(n)]
                first = [(image(channels, rng.randrange(1 << k)) ^ (d << (3*i)),
                          rng.randrange(2)) for i, d in enumerate(private)]
                second = [(rng.getrandbits(3*n), rng.randrange(2)) for _ in range(n)]
                channel_search(first, private, second)
                count += 1
    return count


def check_hall(rng):
    count = solved = 0
    for n in range(1, 7):
        for _ in range(10):
            cols = [rng.getrandbits(2*n) for _ in range(3*n)]
            chosen = plane_selection(cols)
            hall = all(rank([cols[3*i+j] for i in subset for j in range(3)]) >= 2*len(subset)
                       for s in range(1, n+1) for subset in combinations(range(n), s))
            assert hall == (len(chosen) == 2*n)
            if hall:
                shift = sum(1 << j for j in set(range(3*n))-set(chosen))
                for _ in range(10):
                    b = rng.getrandbits(2*n)
                    coeff = solve_columns([cols[j] for j in chosen], b ^ image(cols, shift))
                    z = shift ^ sum((coeff >> j & 1) << ix for j, ix in enumerate(chosen))
                    assert image(cols, z) == b and all((z >> (3*i) & 7) for i in range(n))
                    solved += 1
            count += 1
    return count, solved


def cyclic_example(n):
    first = [sum((1 << (i % 2)) << (3*j) for j in range(n)) for i in range(n)]
    second = [(4 << (3*((i-1) % n))) ^ (5 << (3*((i-2) % n))) for i in range(n)]
    for s in range(1, n+1):
        for subset in combinations(range(n), s):
            mask = sum(7 << (3*i) for i in subset)
            assert rank([v & mask for i in subset for v in (first[i], second[i])]) < 2*s
    assert all(any(rank([r >> (3*j) & 7 for r in choices]) >= 2 for j in range(n))
               for choices in product(*[(a, b, a ^ b) for a, b in zip(first, second)]))
    return first, second


def choices(cols, i):
    return ([(y << (2*i), 0) for y in range(1, 4)] +
            [(image(cols[3*i:3*i+3], z), z) for z in range(1, 8)])


def tail_parity(cols, k, target):
    n = len(cols) // 3
    result = 0
    for size in range(min(2*k, n-k)+1):
        for rows in combinations(range(k, n), size):
            selected = set(rows)
            matrix = []
            for i in range(k, n):
                if i in selected:
                    matrix.extend(cols[3*i:3*i+3])
                else:
                    matrix.extend([1 << (2*i), 2 << (2*i)])
            dimension = len(matrix)
            result ^= (rank(matrix) == dimension and rank(matrix + [target]) == dimension)
    return result


def unrestricted(cols, target):
    n = len(cols) // 3
    residual = target
    word = 0
    for i in range(n):
        for contribution, z in choices(cols, i):
            if tail_parity(cols, i+1, residual ^ contribution):
                residual ^= contribution
                word |= z << (3*i)
                break
        else:
            raise AssertionError('odd prefix had no odd child')
    y = target ^ image(cols, word)
    assert not residual and all(bool(y >> (2*i) & 3) != bool(word >> (3*i) & 7)
                                for i in range(n))
    return word


def check_tails(rng):
    comparisons = solves = 0
    for n in range(1, 8):
        for _ in range(4):
            cols = [rng.getrandbits(2*n) for _ in range(3*n)]
            if n <= 3:
                counts = {0: 1}
                for k in range(n, -1, -1):
                    for target in range(1 << (2*n)):
                        assert tail_parity(cols, k, target) == (counts.get(target, 0) % 2)
                        comparisons += 1
                    if k:
                        expanded = {}
                        for val, _ in choices(cols, k-1):
                            for acc, count in counts.items():
                                expanded[acc ^ val] = expanded.get(acc ^ val, 0) + count
                        counts = expanded
            for _ in range(6):
                unrestricted(cols, rng.getrandbits(2*n))
                solves += 1
    return comparisons, solves


if __name__ == '__main__':
    rng = Random(790611)
    print('local signature covers', check_local())
    print('tagged parity comparisons with full cubes', check_parity(rng))
    print('dense projected-channel witnesses', check_channel(rng))
    print('Hall comparisons, full-plane witnesses', check_hall(rng))
    a, b = cyclic_example(6)
    for target in range(64):
        channel_search([(x, target >> i & 1) for i, x in enumerate(a)], [0]*6,
                       [(y, rng.randrange(2)) for y in b])
    print('six-site cyclic witnesses without a principal plane pivot or aligned planes', 64)
    print('unrestricted tail parity comparisons, reconstructed witnesses', check_tails(rng))
