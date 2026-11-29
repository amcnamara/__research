"""Check distance to the full signed target after two dependent pivots connect repeated sheets."""

from collections import Counter, defaultdict, deque
from fractions import Fraction
from itertools import combinations, product
from random import Random

from check_imperfect_whole_star_fibers import cyclic_cells
from check_unconditioned_three_occurrence_native_sources import literal_score
from exact_exterior_sign_balance_on_the_complete_pivot_reduction import DEGREE, log_bounds
from one_exterior_parity_per_lifted_pivot import StarChecks
from rounding_imperfect_whole_star_fibers import BinaryFiber, basis_profile


def select_occurrences(checks, plant):
    excluded = set(checks.basis)
    true_passive, false = {}, {}
    for p, a, b in checks.model.rows:
        if abs(p) not in excluded:
            for lit in (a, b):
                if plant[abs(lit)] ^ (lit < 0):
                    if p < 0:
                        true_passive[abs(lit)] = abs(p)
                else:
                    false[abs(lit)] = abs(p)
    site = min(true_passive.keys() & false.keys())
    return site, (true_passive[site], false[site])


def sheet_rows(rows, count, marked, pivots):
    stride = max(abs(v) for row in rows for v in row)
    output = []
    for sheet in range(count):
        for p, a, b in rows:
            target = (sheet+1) % count if p < 0 and -p in pivots else sheet
            external = []
            for lit in (a, b):
                sign = (lit < 0) ^ (abs(p) in pivots and abs(lit) == marked)
                name = target*stride + abs(lit)
                external.append(-name if sign else name)
            name = abs(p) + sheet*stride
            output.append((-name if p < 0 else name, *external))
    return output, stride


def five_omissions(repeats):
    rows = []
    next_p = 6
    plant = {i: (i-1) % 2 for i in range(1, 6)}
    for i in range(5):
        a, b, c, d = (1+(i+j)%5 for j in range(4))
        positive = (a, b) if plant[a] != plant[b] else (a, -b)
        passive = (c, -d) if positive[1] > 0 else (c, d)
        for _ in range(repeats):
            for sign in (1, -1):
                rows.extend(((next_p, sign*positive[0], sign*positive[1]),
                             (-next_p, sign*passive[0], sign*passive[1])))
                plant[next_p] = 0
                next_p += 1
    return rows, plant


def sheet_distances():
    rows, plant = five_omissions(65)
    cell = StarChecks(rows, half=1)
    assert len(cell.basis) == 4 and literal_score(rows, plant) == 0
    site, pair = select_occurrences(cell, plant)
    sheets = 3
    received, stride = sheet_rows(rows, sheets, site, pair)
    full = StarChecks(received, half=1)
    assert len(full.basis) == 4*sheets and len(full.model.sites) == sheets
    assert literal_score(received, {v+j*stride: bit for j in range(sheets) for v, bit in plant.items()}) == 0
    signs = Counter(v for _, a, b in received for v in (a, b))
    assert all(signs[v] == signs[-v] for v in signs)
    masks = full.masks
    width = 5
    local = (1 << width) - 1
    internal = [p for p in cell.masks if p not in pair]
    pure = [sum((word & masks[p]).bit_count() % 2 for p in internal) for word in range(local+1)]
    full_distance = min(sum((word & mask).bit_count() % 2 for mask in cell.masks.values())
                        for word in range(1, local))
    assert full_distance == 260
    mixed = {}
    for first, second in product(range(local+1), repeat=2):
        packed = first | (second << width)
        mixed[first, second] = sum(full.target[p] ^ ((packed & masks[p]).bit_count() % 2) for p in pair)
    rng = Random(89335)
    lowest, multiplicity = {}, Counter()
    direct = 0
    for words in product(range(local+1), repeat=sheets):
        j = sum(w not in (0, local) for w in words)
        distance = sum(pure[w]+mixed[w, words[(i+1)%sheets]] for i, w in enumerate(words))
        assert distance >= 2*sheets + (full_distance-6)*j
        if distance < lowest.get(j, 10**9):
            lowest[j], multiplicity[j] = distance, 0
        multiplicity[j] += int(distance == lowest[j])
        if rng.randrange(256) == 0:
            word = {v+i*stride: (w>>(v-1))&1 for i, w in enumerate(words) for v in cell.names}
            assert sum(full.errors(word).values()) == distance
            direct += 1
    assert lowest[0] == 2*sheets and multiplicity[0] == 1 << sheets
    return full_distance, 32**sheets, direct, sorted(lowest.items())


def full_width():
    rows = cyclic_cells(61, 14)
    cell = StarChecks(rows)
    plant = {v: (v-1)%2 for v in cell.names} | dict.fromkeys(cell.model.pivots, 0)
    site, pivots = select_occurrences(cell, plant)
    received, stride = sheet_rows(rows, 4, site, pivots)
    checks = StarChecks(received)
    signs = Counter(v for _, a, b in received for v in (a, b))
    assert set(signs.values()) == {60}
    assert literal_score(received, {v+i*stride: b for i in range(4) for v, b in plant.items()}) == 0
    center, basis = basis_profile(checks)
    assert len(basis) == 240 and sum(checks.errors(center).values()) == 8
    fiber = BinaryFiber(checks, center)
    prices = []
    for bits in product((0, 1), repeat=4):
        word, cost = fiber.from_flags(dict(zip(sorted(-g for g in checks.model.sites), bits)))
        assert cost == literal_score(received, word) >= 4*(14*61-30) > 3*len(rows)*4/32
        prices.append(cost)
    return len(received), len(basis), min(prices), max(prices)


def girth(rows):
    graph = defaultdict(set)
    for p, a, b in rows:
        for v in (a, b):
            graph[abs(p)].add(abs(v))
            graph[abs(v)].add(abs(p))
    best = len(graph)+1
    for root in graph:
        dist = {root: (0, None)}
        queue = deque((root,))
        while queue:
            u = queue.popleft()
            length, parent = dist[u]
            if 2*length >= best:
                continue
            for v in graph[u]:
                if v not in dist:
                    dist[v] = (length+1, u)
                    queue.append(v)
                elif v != parent:
                    best = min(best, length+dist[v][0]+1)
    return best


def covering_geometry():
    # Two cyclic difference packings have no repeated pair, giving parent girth at least six.
    n = 67
    templates = [(0, 1, 4, 10)]
    occupied = {(a-b)%n for a in templates[0] for b in templates[0] if a != b}
    for tail in combinations(range(1, n), 3):
        block = (0, *tail)
        delta = {(a-b)%n for a in block for b in block if a != b}
        if len(delta) == 12 and not delta & occupied:
            templates.append(block)
            break
    assert len(templates) == 2
    rows = []
    for j, block in enumerate(templates):
        for i in range(n):
            a, b, c, d = (1+(t+i)%n for t in block)
            p = n+1+j*n+i
            rows.extend(((p, a, b), (-p, c, d)))
    before = girth(rows)
    assert before >= 6
    values = []
    for h in (2, 3, 5):
        joined, stride = sheet_rows(rows, h, 0, (n+1, 2*n+1))
        assert Counter(tuple((abs(x)-1)%stride+1 for x in row) for row in joined) == {
            tuple(map(abs, row)): h for row in rows}
        values.append(girth(joined))
    assert min(values) >= before
    return before, values


def rate():
    d = DEGREE
    top = d.bit_length()-1
    upper_log2 = log_bounds(Fraction(2))[1]
    ld = top*upper_log2+log_bounds(Fraction(d, 1 << top))[1]
    l60 = 5*upper_log2+log_bounds(Fraction(60, 32))[1]
    constant = (1999*(-Fraction(d,60)+9+6*ld)+7+4*ld+Fraction(d,2)*(1+l60))/2000
    slope = Fraction(1999*5+3, 2000)-Fraction(d, 4000)
    assert constant < -Fraction(d,100) and slope < -700
    assert 350-256 == 94 and 257-2-4 == 251 and Fraction(118,251) < Fraction(1,2)
    return float(constant), float(slope)


if __name__ == "__main__":
    print("Signed-pool coefficient bounds", rate())
    print("Cell distance, complete words, direct scores and minimum by number of changed cells", sheet_distances())
    print("Full-width rows, rank and constant-fiber loss range", full_width())
    print("Girth before and after sheet permutations", covering_geometry())
