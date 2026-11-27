"""Finite truth-table checks for signed two-shore and residual reconstruction."""
from functools import lru_cache
from itertools import combinations, product
from random import Random


@lru_cache(None)
def literals(n):
    """Truth tables for each input bit and its complement."""
    full = (1 << (1 << n)) - 1
    masks = []
    for i in range(n):
        step = 1 << i
        ones = sum(((1 << step) - 1) << j for j in range(step, 1 << n, 2*step))
        masks.append((full ^ ones, ones))
    return masks


def table(n, clauses, pins=()):
    value = (1 << (1 << n)) - 1
    word = literals(n)
    for i, a, j, b in clauses:
        value &= ~(word[i][a] & word[j][b])
    for i, a in pins:
        value &= word[i][a]
    return value


def semantic(n, truth):
    missing = {}
    word = literals(n)
    for i, j in combinations(range(n), 2):
        gaps = [(a, b) for a, b in product(range(2), repeat=2)
                if not (word[i][a] & word[j][b] & truth)]
        if len(gaps) > 1:
            return None  # forced site or equivalent representatives
        if gaps:
            missing[i, j] = gaps[0]
            missing[j, i] = gaps[0][::-1]
    return missing


def free(sites, gaps):
    return all((i, j) not in gaps for i, j in combinations(sites, 2))


def toggle(terms, item):
    if item in terms:
        terms.remove(item)
    else:
        terms.add(item)


def pin_cube(cube, site, value):
    mask, ones = cube
    if mask >> site & 1 and (ones >> site & 1) != value:
        return None
    return mask | (1 << site), ones | (value << site)


def multiply(left, right):
    """Coefficientwise product of two binary sums of subcubes."""
    terms = set()
    for m, x in left:
        for n, y in right:
            if not ((x ^ y) & m & n):
                toggle(terms, (m | n, x | y))
    return terms


def evaluate(n, terms):
    result = 0
    full = (1 << (1 << n)) - 1
    word = literals(n)
    for mask, ones in terms:
        term = full
        while mask:
            bit = mask & -mask
            term &= word[bit.bit_length()-1][bool(ones & bit)]
            mask ^= bit
        result ^= term
    return result


def pair_expansion(left, right, gaps):
    assert free(left, gaps) and free(right, gaps)
    active = {}
    rows = []
    for i in left:
        row = 0
        for index, j in enumerate(right):
            if (i, j) not in gaps:
                continue
            a, b = gaps[i, j]
            # This checks one polarity per endpoint against every incident edge.
            assert active.setdefault(i, a) == a and active.setdefault(j, b) == b
            row |= 1 << index
        rows.append(row)
    unions = {0}
    for row in rows:
        unions |= {u | row for u in unions}
    equalities = {}
    terms = set()
    for u in sorted(unions, key=int.bit_count):
        equality = {u}
        for smaller, expression in equalities.items():
            if (smaller & u) == smaller:
                equality ^= expression
        equalities[u] = equality
        for bound in equality:
            cube = (0, 0)
            for i, row in zip(left, rows):
                if row & ~bound:
                    cube = pin_cube(cube, i, 1-active[i])
            for index, j in enumerate(right):
                if u >> index & 1:
                    cube = pin_cube(cube, j, 1-active[j])
            toggle(terms, cube)
    return terms, active


def check_all_four():
    n = 4
    seen = set()
    word = literals(n)
    full = (1 << 16) - 1
    pairs = list(combinations(range(n), 2))
    choices = [[full, *(full ^ (word[i][a] & word[j][b]) for a, b in [(1, 1), (0, 1), (1, 0)])]
               for i, j in pairs]
    count = valid = 0
    for entries in product(*choices):
        truth = full
        for entry in entries:
            truth &= entry
        if truth in seen:
            continue
        seen.add(truth)
        gaps = semantic(n, truth)
        if gaps is None:
            continue
        valid += 1
        for friend in (1, 2, 3):
            left = (0, friend)
            right = tuple(x for x in range(n) if x not in left)
            if free(left, gaps) and free(right, gaps):
                expansion, _ = pair_expansion(left, right, gaps)
                assert evaluate(n, expansion) == truth
                count += 1
    return len(seen), valid, count


def rank_height(n, gaps):
    @lru_cache(None)
    def rank(i):
        below = [rank(j) for j in range(n) if gaps.get((j, i)) == (1, 0)]
        return 1 + max(below, default=0)
    return max(map(rank, range(n)))


def feasible_residuals(n, shores, residual, gaps, truth):
    word = literals(n)
    height = rank_height(n, gaps)
    alpha = max(len(s) for size in range(len(residual)+1)
                for s in combinations(residual, size) if free(s, gaps))
    unconstrained = {(0, 0)}
    pair_polarities = {}
    for u, v in combinations(shores, 2):
        terms, active = pair_expansion(u, v, gaps)
        unconstrained = multiply(unconstrained, terms)
        for i, a in active.items():
            pair_polarities.setdefault(i, set()).add(a)
    result = {}
    seen_pins = {}
    for y in product(range(2), repeat=len(residual)):
        fiber = truth
        for j, b in zip(residual, y):
            fiber &= word[j][b]
        if not fiber:
            continue
        assert sum(y) <= height*alpha
        pins = (0, 0)
        for shore in shores:
            for i in shore:
                allowed = {a for a in range(2)
                           if all(gaps.get((i, j)) != (a, b) for j, b in zip(residual, y))}
                assert allowed == {a for a in range(2) if fiber & word[i][a]}
                if len(allowed) == 1:
                    a = next(iter(allowed))
                    pins = pin_cube(pins, i, a)
                    seen_pins.setdefault(i, set()).add(a)
        result[y] = multiply(unconstrained, {pins})
    return result, any(len(s) == 2 for s in pair_polarities.values()), any(
        len(s) == 2 for s in seen_pins.values())


def check_physical(clauses, shores, residual, layout):
    """layout gives a represented variable and physical flip, or a fixed bit."""
    n = 1+max(i for i, _ in layout if i is not None)
    truth = table(n, clauses)
    gaps = semantic(n, truth)
    if gaps is None or not all(free(s, gaps) for s in shores):
        return None
    fibers, mixed_cut, mixed_pin = feasible_residuals(n, shores, residual, gaps, truth)
    physical_terms = set()
    for y, terms in fibers.items():
        assigned = dict(zip(residual, y))
        for mask, ones in terms:
            cube = (0, 0)
            for p, (i, flip) in enumerate(layout):
                if i is None or i in assigned:
                    cube = pin_cube(cube, p, (0 if i is None else assigned[i]) ^ flip)
                elif mask >> i & 1:
                    cube = pin_cube(cube, p, (ones >> i & 1) ^ flip)
            toggle(physical_terms, cube)

    physical_cnf, first, pins = [], {}, []
    for site, (i, flip) in enumerate(layout):
        if i is None:
            pins.append((site, flip))
        elif i in first:
            rep, sign = first[i]
            for b in range(2):
                physical_cnf.append((rep, b ^ sign, site, (1-b) ^ flip))
        else:
            first[i] = site, flip
    for i, a, j, b in clauses:
        pi, si = first[i]
        pj, sj = first[j]
        physical_cnf.append((pi, a ^ si, pj, b ^ sj))
    assert evaluate(len(layout), physical_terms) == table(len(layout), physical_cnf, pins)
    return len(fibers), mixed_cut, mixed_pin


def check_multi():
    rng = Random(31031)
    # 4=>0 conflicts with 2 through 0, while 6 and 7 impose opposite values on 1.
    clauses = [(0, 1, 2, 1), (0, 0, 4, 1), (6, 1, 1, 0), (7, 1, 1, 1),
               (6, 1, 8, 0), (7, 1, 8, 0), (3, 1, 5, 0)]
    totals = [0, 0, 0, 0]
    for trial in range(70):
        extra = []
        for _ in range(trial % 5):
            i, j = rng.sample(range(9), 2)
            a, b = rng.choice([(1, 0), (0, 1), (1, 1)])
            extra.append((i, a, j, b))
        shores = ((0, 1), (2, 3), (4, 5))
        residual = (6, 7, 8)
        # Some trials move a formerly free representative into the residual
        # before giving it additional physical copies, as in BJ-COPIES.
        if trial % 3 == 1:
            shores = ((0,), (2, 3), (4, 5))
            residual = (1, 6, 7, 8)
        copied = rng.choice(residual)
        layout = [(i, rng.randrange(2)) for i in range(9)]
        layout += [(copied, 0), (copied, 1), (None, trial % 2)]
        rng.shuffle(layout)
        value = check_physical(clauses+extra, shores, residual, layout)
        if value is not None:
            totals[0] += 1
            for j, count in enumerate(value, 1):
                totals[j] += count
    assert min(totals) > 0
    return tuple(totals)


if __name__ == "__main__":
    print("four-site relations, reduced relations, full signed cuts:", check_all_four())
    print("physical formulas, feasible residual assignments, mixed-cut and mixed-pin cases:", check_multi())
