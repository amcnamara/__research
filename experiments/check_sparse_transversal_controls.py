"""Exact-one permutation checks on all Boolean r-by-r banks, including all 2^25 five-by-five words."""

from itertools import combinations, permutations


def cyclic_reservations(r):
    """Sets J separating j from the two cyclic neighbors i and i−1."""
    if r < 2:
        raise ValueError("need at least two row indices")
    classes = [list(range(parity, r - (r % 2), 2)) for parity in (0, 1)]
    if r % 2:
        classes.append([r-1])
    subsets = set()
    for group in classes:
        subsets.add(tuple(group))
        for bit in range((len(group)-1).bit_length()):
            for sign in (0, 1):
                subset = tuple(j for i, j in enumerate(group) if (i >> bit) & 1 == sign)
                if subset:
                    subsets.add(subset)
    return tuple(sorted(subsets))


def adjacent_checks(r):
    """A deterministic O(r log r) family; one of two adjacent diagonals may be selected."""
    checks = {tuple((i+k) % r for i in range(r)) for k in range(r)}
    for selected in cyclic_reservations(r):
        b = set(selected)
        assert not any((i+1) % r in b for i in b)
        # The adjacent swaps are disjoint. Complete them first, then translate
        # all columns, so even after deduplication every cell has equal degree.
        swapped = list(range(r))
        for j in b:
            other = (j+1) % r
            swapped[j], swapped[other] = swapped[other], swapped[j]
        for k in range(r):
            checks.add(tuple((j+k) % r for j in swapped))
    return tuple(sorted(checks))


def permutation_masks(r, checks):
    result = []
    for perm in checks:
        if len(perm) != r or set(perm) != set(range(r)):
            raise ValueError("invalid transversal")
        result.append(sum(1 << (r*i+j) for i, j in enumerate(perm)))
    return result


def line_masks(r):
    rows = [((1 << r)-1) << (r*i) for i in range(r)]
    columns = [sum(1 << (r*i+j) for i in range(r)) for j in range(r)]
    return rows, columns


def exact_count_sets(planes, universe):
    """Entry j is a set of Boolean words at which exactly j planes are true."""
    counts = [universe]
    for plane in planes:
        counts = [(a & ~plane) | (b & plane)
                  for a, b in zip([*counts, 0], [0, *counts])]
    return counts


def add_failure(planes, carry):
    """Add a 0/1 failure to many integer counters packed as bit planes."""
    i = 0
    while carry:
        if i == len(planes):
            planes.append(carry)
            break
        planes[i], carry = planes[i] ^ carry, planes[i] & carry
        i += 1


def smallest_counter(planes, candidates):
    value = 0
    for i in reversed(range(len(planes))):
        zeros = candidates & ~planes[i]
        if zeros:
            candidates = zeros
        else:
            value |= 1 << i
    return value


def cube_profile(r, checks):
    """Return zero count and minimum violations by distance (all words; words of size r)."""
    if not 2 <= r <= 5:
        raise ValueError("finite cube control expects r=2 through 5")
    tests = permutation_masks(r, checks)
    rows, columns = line_masks(r)
    width = r*((r+1)//2)
    suffixes = 1 << width
    universe = (1 << suffixes)-1
    tail_mask = (1 << width)-1
    # Bit x in var[i] is the ith bit of suffix assignment x.
    var = [(universe // (1 + (1 << (1 << i)))) << (1 << i) for i in range(width)]

    def tail_layers(mask):
        return exact_count_sets([plane for i, plane in enumerate(var) if mask >> i & 1], universe)

    tails = [tail_layers(test) for test in tests]
    weights = tail_layers(tail_mask)
    lines = []
    for line in rows+columns:
        layers = tail_layers(line)
        caps = []
        cumulative = 0
        for i in range(r+1):
            if i < len(layers):
                cumulative |= layers[i]
            caps.append(cumulative)
        lines.append((line, caps))

    minima = {}
    slice_minima = {}
    zero_count = 0
    total = 0
    for prefix in range(1 << (r*r-width)):
        head = prefix << width
        prefix_weight = prefix.bit_count()
        counters = []
        passing = universe
        for test, tail in zip(tests, tails):
            head_count = (head & test).bit_count()
            passed = tail[1-head_count] if head_count <= 1 else 0
            add_failure(counters, universe ^ passed)
            passing &= passed
        zero_count += passing.bit_count()

        # d_H(word, closest line) = |word| + r − 2 max_line |word intersect line|.
        previous = 0
        for height in range(r+1):
            within = universe
            for line, caps in lines:
                cap = height - (head & line).bit_count()
                if cap < 0:
                    within = 0
                    break
                within &= caps[cap]
            exact = within & ~previous
            previous = within
            if not exact:
                continue
            for weight, wset in enumerate(weights, start=prefix_weight):
                candidates = exact & wset
                if candidates:
                    total += candidates.bit_count()
                    distance = weight+r-2*height
                    value = smallest_counter(counters, candidates)
                    minima[distance] = min(value, minima.get(distance, value))
                    if weight == r:
                        slice_minima[distance] = min(value, slice_minima.get(distance, value))
    assert total == 1 << (r*r)
    return zero_count, dict(sorted(minima.items())), dict(sorted(slice_minima.items()))


def literal_profile(r, tests):
    masks = permutation_masks(r, tests)
    rows, cols = line_masks(r)
    zero, broad, narrow = 0, {}, {}
    for word in range(1 << (r*r)):
        loss = sum((word & mask).bit_count() != 1 for mask in masks)
        zero += loss == 0
        dist = min((word ^ line).bit_count() for line in rows+cols)
        broad[dist] = min(broad.get(dist, loss), loss)
        if word.bit_count() == r:
            narrow[dist] = min(narrow.get(dist, loss), loss)
    return zero, broad, narrow


def parent_controls(r, checks):
    """Every legal opposite line uses one private cell from each supplied row."""
    rows, cols = line_masks(r)
    tests = permutation_masks(r, checks)
    assert all(all((test & line).bit_count() == 1 for test in tests) for line in rows+cols)
    cases = 0
    for parents, other in ((rows, cols), (cols, rows)):
        for n in range(r+1):
            for chosen in combinations(parents, n):
                support = sum(chosen)  # lines of a single orientation are disjoint
                for target in other:
                    assert (target & ~support).bit_count() == r-n
                    cases += 1
    return cases


def main():
    parent_tests = 0
    words = 0
    for r in range(2, 6):
        menus = {
            "shifts": [tuple((i+d) % r for i in range(r)) for d in range(r)],
            "adjacent": adjacent_checks(r),
            "complete": tuple(permutations(range(r))),
        }
        for name, checks in menus.items():
            result = cube_profile(r, checks)
            zero, broad, slice_minimum = result
            if name == "adjacent":
                masks = permutation_masks(r, checks)
                assert {sum((word >> j) & 1 for word in masks) for j in range(r*r)} == {len(checks)//r}
                assert len(checks) == {2: 2, 3: 6, 4: 24, 5: 40}[r]
                if r == 5:
                    assert tuple(broad[d] for d in range(21)) == (
                        0, 8, 8, 10, 8, 11, 13, 14, 17, 18, 20,
                        24, 26, 29, 30, 35, 36, 40, 40, 40, 40)
                    assert slice_minimum == {0: 0, 2: 8, 4: 8, 6: 13, 8: 20}
            if name == "shifts":
                assert zero == r**r
            else:
                assert zero == 2*r and all(v > 0 for d, v in broad.items() if d)
            if r <= 3:
                assert literal_profile(r, checks) == result
            print(r, name, len(checks), zero, "all distances", tuple(broad.values()),
                  "weight-r distances", slice_minimum, flush=True)
            words += 1 << (r*r)
        parent_tests += parent_controls(r, menus["adjacent"])

    separator_tests = 0
    for r in (2, 3, 4, 5, 7, 8, 15, 16, 31, 32, 63, 64, 100):
        family = list(map(set, cyclic_reservations(r)))
        for i in range(r):
            for j in set(range(r)) - {i, (i-1) % r}:
                assert any(j in subset and i not in subset and (i-1) % r not in subset
                           for subset in family)
                separator_tests += 1
        assert len(family) <= 3*(1+2*(r-1).bit_length())
    print(words, "matrix/check-family pairs,", parent_tests, "parent support tests,",
          separator_tests, "ordered-pair separations")


if __name__ == "__main__":
    main()
