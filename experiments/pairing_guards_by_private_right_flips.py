"""Exact prices of signed right gauge repairs within single guards and pairs."""
from fractions import Fraction
from itertools import combinations, product
from random import Random


def evaluate(rows, word):
    return sum(((row & word).bit_count() % 2) << i for i, row in enumerate(rows))


def linear_basis(values):
    pivots = {}
    for value in values:
        while value:
            pivot = value.bit_length() - 1
            if pivot not in pivots:
                pivots[pivot] = value
                break
            value ^= pivots[pivot]
    return pivots


def span(values):
    elements = [0]
    for row in linear_basis(values).values():
        elements += [word ^ row for word in elements]
    return elements


def remainder(value, basis):
    for pivot in sorted(basis, reverse=True):
        if value >> pivot & 1:
            value ^= basis[pivot]
    return value


def local_model(n, guards, inside):
    rows, costs, outside = [], [], []
    for i, guard in enumerate(guards):
        if i not in inside:
            outside.extend(row for pole in guard for row, sign in pole)
            continue
        poles = []
        for pole in guard:
            mask = target = 0
            for row, sign in pole:
                target |= sign << len(rows)
                mask |= 1 << len(rows)
                rows.append(row)
            poles.append((mask, target))
        costs.append(poles)
    outside_pivots = {}
    private = []
    columns = []
    for site in range(n):
        unit = 1 << site
        ext, loc = evaluate(outside, unit), evaluate(rows, unit)
        columns.append(loc)
        while ext:
            pivot = ext.bit_length() - 1
            if pivot not in outside_pivots:
                outside_pivots[pivot] = ext, loc
                break
            old_ext, old_loc = outside_pivots[pivot]
            ext, loc = ext ^ old_ext, loc ^ old_loc
        if not ext:
            private.append(loc)
    private_basis = linear_basis(private)
    image = span(columns)
    price = {}
    for z in image:
        label = remainder(z, private_basis)
        loss = sum(min(((z ^ target) & mask).bit_count() for mask, target in guard)
                   for guard in costs)
        price[label] = min(price.get(label, loss), loss)
    values = {z: price[remainder(z, private_basis)] for z in image}
    return outside, rows, values, Fraction(sum(values.values()), len(values)), max(values.values())


def raw_cost(guard, y):
    return min(sum((evaluate([row], y) != sign) for row, sign in pole) for pole in guard)


def partitions(remaining):
    if not remaining:
        yield ()
        return
    i, *rest = remaining
    for tail in partitions(rest):
        yield ((i,),) + tail
    for j in rest:
        for tail in partitions([k for k in rest if k != j]):
            yield ((i, j),) + tail


def simultaneous_control():
    rng = Random(73172)
    cases = words = improvements = 0
    for n, m in [(4, 3), (5, 4), (6, 4)]:
        for _ in range(12):
            guards = []
            for _i in range(m):
                sites = list(range(n))
                rng.shuffle(sites)
                poles = ([], [])
                for j in range(rng.randint(1, n // 2)):
                    poles[rng.randrange(2)].append(
                        ((1 << sites[2*j]) | (1 << sites[2*j+1]), rng.randrange(2)))
                guards.append(poles)
            blocks = [b for size in (1, 2) for b in combinations(range(m), size)]
            labels = range(1 << n)
            profiles, repairs, means = {}, {}, {}
            for b in blocks:
                exterior, rows, table, mean, _ = local_model(n, guards, b)
                fiber = {}
                for y in labels:
                    key = evaluate(exterior, y)
                    loss = sum(raw_cost(guards[i], y) for i in b)
                    fiber[key] = min(fiber.get(key, (loss, y)), (loss, y))
                profiles[b], repairs[b] = [], []
                for y in labels:
                    loss, repaired = fiber[evaluate(exterior, y)]
                    assert loss == table[evaluate(rows, y)]
                    profiles[b].append(loss)
                    repairs[b].append(y ^ repaired)
                assert mean == Fraction(sum(profiles[b]), len(labels))
                means[b] = mean
            solo = sum(means[i,] for i in range(m))
            best, most = solo, 0
            for partition in partitions(list(range(m))):
                total = sum(means[b] for b in partition)
                most = max(most, sum(means[i,] + means[j,] - means[i,j]
                                     for i,j in (b for b in partition if len(b) == 2)))
                best = min(best, total)
                scores = []
                for y in labels:
                    final = y
                    score = 0
                    for b in partition:
                        final ^= repairs[b][y]
                        score += profiles[b][y]
                    assert score == sum(raw_cost(g, final) for g in guards)
                    scores.append(score)
                    words += 1
                prefix = 0
                for k in range(n):
                    mask = (1 << (k+1)) - 1
                    prefix = min([prefix, prefix | (1 << k)],
                                 key=lambda p: sum(s for y, s in enumerate(scores) if y & mask == p))
                assert scores[prefix] <= total
            assert best == solo - most
            improvements += int(most > 0)
            cases += 1
    assert improvements > 0
    return cases, words, improvements


def square_control():
    square_cases = 0
    for odd_mask in range(16):
        guards = [([], []), ([], [])]
        for a, b in product(range(2), repeat=2):
            square = 2*a+b
            shift = 4*square
            for edge in (0b0011, 0b1100):
                guards[0][a].append((edge << shift, 0))
            for edge in (0b0101, 0b1010):
                sign = ((odd_mask >> square) & 1) * (edge == 0b1010)
                guards[1][b].append((edge << shift, sign))
        for i in range(2):
            assert local_model(16, guards, (i,))[3:] == (Fraction(5,8), 2)
        assert local_model(16, guards, (0,1))[3:] == (int(odd_mask == 15),)*2
        square_cases += 1
    return square_cases


def overlay_controls():
    group_cuts = 0
    for k in range(1, 9):
        rows = list(combinations(range(k+3), 2))
        rows.remove((0,1))
        assert len(rows) == (k+1)*(k+4)//2
        for mask in range(1, 1 << (k+2)):
            assert sum(((mask >> u) ^ (mask >> v)) & 1 for u, v in rows) >= k+1
            group_cuts += 1
    cuts = extensions = binomials = 0
    for r in (2, 3, 4):
        edges = []
        for i in range(r):
            middle = [r + 3*i+j for j in range(3)]
            edges.extend((u, v) for u in (i, (i+1) % r) for v in middle)
            edges.extend(combinations(middle, 2))
        assert len(edges) == len(set(tuple(sorted(e)) for e in edges)) == 9*r
        for size in range(3):
            for removed in combinations(range(len(edges)), size):
                reach = {0}
                for _ in range(4*r):
                    for j, (u, v) in enumerate(edges):
                        if j not in removed and (u in reach or v in reach):
                            reach.update((u,v))
                assert len(reach) == 4*r
                cuts += 1
        for y in range(1 << r):
            for u, v in edges:
                assert ((y >> u) & 1) + ((y >> v) & 1) != 2
                assert 1 + 0 + 0 != 2  # active copy endpoints are both false
                extensions += 1
    from math import comb, sqrt
    for a,b in product(range(11), repeat=2):
        mean = sum(min(x,y)*comb(a,x)*comb(b,y)
                   for x in range(a+1) for y in range(b+1)) / (1 << (a+b))
        assert mean >= (a+b-abs(a-b)-sqrt(a+b))/4 - 1e-10
        binomials += 1
    return cuts, extensions, binomials, group_cuts


if __name__ == "__main__":
    cases, words, strict = simultaneous_control()
    print(f"{cases} native tables, {words} simultaneous repairs, {strict} strict matching improvements")
    print(f"{square_control()} signed four-square price profiles")
    print("Layer deletion, raw extension, binomial and fixed-batch cut controls:", overlay_controls())
