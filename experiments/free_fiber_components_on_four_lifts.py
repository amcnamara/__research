"""Complete ordinary-clause search by the incidence components of the free twin pairs."""

from collections import Counter, defaultdict
from itertools import combinations

from affine_product_side_search import solve_rows
from partial_intercepts_on_four_lifts import _choose_parameters, _majority_of_odd_four, _round_kernel


def _components(keys, dirty, occupied):
    """Return the dirty rows in each component, its type, and a usable free slope pair."""
    uses = defaultdict(list)
    for g in dirty:
        for f in keys[g]:
            uses[f].append(g)
    if any(len(groups) > 2 for groups in uses.values()):
        raise ValueError("a fiber meets more than two odd quartets")
    remaining = set(dirty)
    while remaining:
        first = remaining.pop()
        groups = [first]
        free = set()
        for g in groups:
            for f in keys[g]:
                if f not in occupied:
                    free.add(f)
                    for other in uses[f]:
                        if other in remaining:
                            remaining.remove(other)
                            groups.append(other)
        if any(len(uses[f]) == 1 for f in free):
            yield groups, "open", ()
            continue
        pair = next(((a, b) for g in groups for a, b in combinations(keys[g], 2)
                     if a in free and b in free and uses[a] != uses[b]), ())
        if pair:
            yield groups, "nonparallel", pair
        elif len(groups) == 1 and not free:
            yield groups, "single", ()
        elif len(groups) == 2 and len(free) in (1, 2):
            yield groups, "pair" + str(len(free)), ()
        else:
            raise ArithmeticError("unexpected free-fiber incidence component")


def passing_word_by_components(received):
    """Return a named word and checked statistics with ordinary loss at most m/12."""
    keys = sorted(received.groups, key=received.groups.get)
    dirty = {g for g, rhs in enumerate(received.rhs) if rhs.bit_count() % 2}
    occupied = {f for g, key in enumerate(keys) if g not in dirty for f in key}
    components = list(_components(keys, dirty, occupied))
    n = len(received.names)
    bits = [1 << i for i in range(n)]
    rows = [[] for _ in keys]
    for i, g in enumerate(received.group_ids):
        rows[g].append(received._equation(i, (), bits))
    clean = (equation for g, group in enumerate(rows) if g not in dirty for equation in group)
    space = solve_rows(clean, n)
    if space is None:
        raise ValueError("inconsistent clean parity equations")
    word, basis = space
    directions = list(filter(None, basis))

    # The obstruction on an exceptional component is the XOR of its majority errors.
    discrepancies = []
    for groups, kind, _ in components:
        if kind in ("open", "nonparallel"):
            continue
        discrepancy = set()
        for g in groups:
            forms = []
            for mask, rhs in rows[g]:
                form = {1 << j for j, v in enumerate(directions) if (mask & v).bit_count() % 2}
                if ((mask & word).bit_count() ^ rhs) & 1:
                    form.add(0)
                forms.append(form)
            discrepancy ^= _majority_of_odd_four(forms)
        discrepancies.append(discrepancy)
    parameters = _choose_parameters(discrepancies, len(directions)) if discrepancies else 0
    for j, direction in enumerate(directions):
        if (parameters >> j) & 1:
            word ^= direction

    def wrong_majority(g, value):
        return int(sum(((mask & value).bit_count() ^ rhs) & 1 for mask, rhs in rows[g]) == 3)

    site_index = {name: i for i, name in enumerate(received.names)}
    flips = []
    wrong = 0
    for groups, kind, pair in components:
        if kind == "nonparallel":
            a, b = [1 << site_index[received.fibers[f][1]] for f in pair]
            for toggle in (0, a, b, a ^ b):
                if sum(wrong_majority(g, word ^ toggle) for g in groups) % 2 == 0:
                    word ^= toggle
                    break
            else:
                raise ArithmeticError("the unique free quadratic term failed to change parity")
        targets = [wrong_majority(g, word) for g in groups]
        if kind != "open" and sum(targets) % 2:
            targets[0] ^= 1
            wrong += 1
        for g, rhs in zip(groups, targets):
            flips.append((sum(1 << f for f in keys[g] if f not in occupied), rhs))
    fiber_count = len(received.fibers)
    completion = solve_rows(flips, fiber_count)
    if completion is None:
        raise ArithmeticError("the component parity failed to lift")
    free_flips, _ = completion
    site_fibers = [0] * n
    for f, pair in enumerate(received.fibers):
        for name in pair:
            i = site_index[name]
            site_fibers[i] = f
            word ^= ((free_flips >> f) & 1) << i
    _, failed = received.evaluate(word)
    if len(failed) != len(dirty) + 2 * wrong:
        raise ArithmeticError("intercept count disagrees with the parity of the literal rows")
    masks = (sum(1 << f for f in key) for key in keys)
    _, kernel = solve_rows(((mask, 0) for mask in masks), fiber_count)
    word = _round_kernel(received, word, list(filter(None, kernel)), site_fibers, failed)
    loss, final_failed = received.evaluate(word)
    if failed != final_failed or 4 * loss > len(failed) or 3 * len(failed) > received.size:
        raise ValueError("the word failed the tripartite matching-family certificate")
    stats = dict(clean=len(keys)-len(dirty), odd=len(dirty), wrong=wrong,
                 parity_errors=len(failed), loss=loss,
                 components=dict(Counter(kind for _, kind, _ in components)))
    return {name: (word >> i) & 1 for i, name in enumerate(received.names)}, stats


def _run_controls():
    from itertools import product
    from random import Random
    from check_matching_errors_in_four_lift_quartets import encoded_rows, native_scores
    from check_partial_intercepts_on_four_lifts import literal_counts, scrambled_rows
    from matching_errors_in_four_lift_quartets import ReceivedFourLift

    # Port numbers in a triple belong to three distinct shores. The two pair2
    # instances put the remaining occupied sites in distinct or identical clean components.
    fixtures = [
        ([(0, 0, 0), (0, 1, 1), (1, 0, 1), (1, 1, 0)], 4, "nonparallel"),
        ([(0, 0, 0)], 1, "open"),
        ([(0, 0, 0), (0, 1, 1), (1, 0, 2), (2, 2, 0)], 1, "single"),
        ([(0, 0, 0), (0, 1, 1), (1, 0, 1), (1, 1, 0)], 2, "pair1"),
        ([(0, 0, 0), (0, 0, 1), (1, 1, 0), (2, 2, 1)], 2, "pair2"),
        ([(0, 0, 0), (0, 0, 1), (1, 1, 0), (1, 1, 1)], 2, "pair2"),
    ]
    totals = Counter()
    for sites, dirty_count, expected in fixtures:
        keys = [tuple(3 * i + j for j, i in enumerate(key)) for key in sites]
        fibers = sorted({f for key in keys for f in key})
        for seed in range(32):
            rng = Random(316928 + seed)
            used = {}
            markers = []
            for key in keys[:dirty_count]:
                mark = []
                for f in key:
                    side = 1 ^ used[f] if f in used else rng.randrange(2)
                    used[f] = side
                    mark.append(side)
                markers.append(tuple(2 * f + s for f, s in zip(key, mark)))
            base = [(key, sum(v & 1 for v in markers[i]) % 2 if i < dirty_count else rng.randrange(2))
                    for i, key in enumerate(keys)]
            switch = rng.getrandbits(2 * (1 + max(fibers)))
            rows, flags = encoded_rows(base, switch, rng, lambda g, j, v: g < dirty_count and v == markers[g])
            rng.shuffle(rows)
            received = ReceivedFourLift(rows, [(2*f+1, 2*f+2) for f in fibers])
            answer, stats = passing_word_by_components(received)
            assert len(flags) == dirty_count and stats["components"] == {expected: 1}
            assert literal_counts(rows, answer) == (stats["loss"], stats["parity_errors"])
            assert 12 * stats["loss"] <= len(rows)
            for decorated in (False, True):
                size, lost = native_scores(received, answer, decorated)
                assert lost == stats["loss"]
                totals["native_clauses"] += size
            totals[expected] += 1
            totals["rows"] += len(rows)

    for copies, seed in product((3, 5, 11), range(8)):
        rng = Random(771 * copies + seed)
        dirty = {g for g in range(4 * copies) if rng.randrange(5)}
        rows, _, _ = scrambled_rows(copies, dirty, rng.getrandbits(32))
        answer, stats = passing_word_by_components(ReceivedFourLift(rows))
        assert literal_counts(rows, answer) == (stats["loss"], stats["parity_errors"])
        totals["scrambled_instances"] += 1
        totals["rows"] += len(rows)
    return totals


if __name__ == "__main__":
    for name, count in _run_controls().items():
        print(name, count)
