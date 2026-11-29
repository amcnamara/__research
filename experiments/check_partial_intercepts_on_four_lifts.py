"""Check ordinary passage on signed Pasch blocks using literal rows and both native prints."""

from collections import Counter, defaultdict
from itertools import combinations, product
from random import Random

from check_matching_errors_in_four_lift_quartets import native_scores
from matching_errors_in_four_lift_quartets import ReceivedFourLift
from partial_intercepts_on_four_lifts import passing_word


def pasch_chain(copies):
    """The four dirty-capable groups in each block have the incidence graph K4."""
    if copies == 2 or copies < 1:
        raise ValueError("use one block or at least three")
    groups = []
    for block in range(copies):
        origin = 6 * block
        for a, b in product(range(2), repeat=2):
            groups.append((origin + a, origin + 2 + b, origin + 4 + (a ^ b)))
    if copies > 1:
        for block in range(copies):
            groups.append((6 * block, 6 * ((block + 1) % copies) + 2,
                           6 * ((block + 2) % copies) + 4))
    return groups


def scrambled_rows(copies, dirty, seed):
    rng = Random(seed)
    groups = pasch_chain(copies)
    assert all(tuple((fiber % 6) // 2 for fiber in group) == (0, 1, 2)
               for group in groups)
    pairs = [pair for group in groups for pair in combinations(sorted(group), 2)]
    assert len(pairs) == len(set(pairs))
    incidents = defaultdict(list)
    for i in sorted(dirty):
        for fiber in groups[i]:
            incidents[fiber].append(i)
    sides = {}
    for fiber, incident in incidents.items():
        assert len(incident) <= 2
        first = rng.randrange(2)
        for j, i in enumerate(incident):
            sides[fiber, i] = first ^ j

    names = list(range(1, 12 * copies + 1))
    rng.shuffle(names)
    planted = {name: rng.randrange(2) for name in names}
    rows = []
    matching_sites = set()
    for i, group in enumerate(groups):
        marker = tuple(sides[fiber, i] for fiber in group) if i in dirty else None
        twist = sum(marker) % 2 if marker else rng.randrange(2)
        for a, b in product(range(2), repeat=2):
            labels = (a, b, a ^ b ^ twist)
            sites = [names[2 * fiber + side] for fiber, side in zip(group, labels)]
            error = labels == marker
            if error:
                assert matching_sites.isdisjoint(sites)
                matching_sites.update(sites)
            # Select an actual nonempty truth corner at the planting. A flagged row
            # needs even parity, all remaining rows need odd parity.
            corner = rng.choice((3, 5, 6) if error else (1, 2, 4, 7))
            literals = [-v if planted[v] ^ ((corner >> j) & 1) else v
                        for j, v in enumerate(sites)]
            rng.shuffle(literals)
            rows.append(tuple(literals))
    assert len(matching_sites) == 3 * len(dirty)
    rng.shuffle(rows)
    fibers = list(zip(names[::2], names[1::2]))
    return rows, fibers, planted


def literal_counts(rows, word):
    failed = parity = 0
    for row in rows:
        trues = sum(word[abs(lit)] ^ (lit < 0) for lit in row)
        failed += trues == 0
        parity += trues % 2 == 0
    return failed, parity


def exhaustive_small(rows):
    """Enumerate 4096 *complete* original assignments independently of the solver."""
    histogram = Counter()
    for bits in product(range(2), repeat=12):
        word = dict(enumerate(bits, start=1))
        histogram[literal_counts(rows, word)] += 1
    assert sum(histogram.values()) == 4096
    return histogram


def sharp_pasch_bias(seed):
    """Evaluate the sole omitted intercept on every setting of the six twin differences."""
    rows, pairs, planted = scrambled_rows(1, set(range(4)), seed)
    sites = {name: (fiber, side) for fiber, pair in enumerate(pairs)
             for side, name in enumerate(pair)}
    truth = [planted[a] ^ planted[b] for a, b in pairs]
    wrong = 0
    for differences in product(range(2), repeat=6):
        aligned = defaultdict(list)
        for clause in rows:
            labels = [sites[abs(lit)] for lit in clause]
            group = tuple(sorted(fiber for fiber, _ in labels))
            rhs = 1 ^ (sum(lit < 0 for lit in clause) % 2)
            slope = sum(side * differences[fiber] for fiber, side in labels) % 2
            aligned[group].append(rhs ^ slope)
        assert len(aligned) == 4 and all(sum(values) in (1, 3) for values in aligned.values())
        # Each fiber occurs twice across the four groups. Their prescribed majority
        # intercepts can all be attained exactly iff their four-way XOR vanishes.
        discrepancy = sum(sum(values) == 3 for values in aligned.values()) % 2
        relative = [a ^ b for a, b in zip(truth, differences)]
        shores = [relative[j] ^ relative[j+1] for j in (0, 2, 4)]
        assert discrepancy == (len(set(shores)) > 1)
        wrong += discrepancy
    assert wrong == 48
    return wrong


def check_one(copies, dirty, seed, small=False):
    rows, pairs, planted = scrambled_rows(copies, dirty, seed)
    assert literal_counts(rows, planted) == (0, len(dirty))
    # The isolated Pasch has indistinguishable same-shore base neighborhoods.
    # In the connected chains the clean joining triples distinguish all the fibers.
    received = ReceivedFourLift(rows, pairs if copies == 1 else None)
    assert {frozenset(p) for p in received.fibers} == {frozenset(p) for p in pairs}
    if len(dirty) == 4 * copies:
        # Clean joining triples are disjoint and meet three different blocks.
        # In particular the previous clean-component criterion rejects these cases.
        try:
            received.corrected_errors()
        except ValueError as error:
            assert "crosses clean" in str(error)
        else:
            raise AssertionError("the earlier decoder accepted a three-component group")
    answer, stats = passing_word(received)
    loss, parity = literal_counts(rows, answer)
    clean = len(rows) // 4 - len(dirty)
    assert (stats["clean"], stats["odd"]) == (clean, len(dirty))
    assert (stats["loss"], stats["parity_errors"]) == (loss, parity)
    assert 4 * loss <= parity == len(dirty) + 2 * stats["wrong"]
    assert 4 * stats["wrong"] <= 3 * stats["omitted"]
    assert 4 * stats["omitted"] <= 4 * clean + len(dirty)
    assert 100 * loss <= 9 * len(rows) and 32 * loss < 3 * len(rows)
    if not dirty:
        assert loss == parity == 0
    if small:
        histogram = exhaustive_small(rows)
        assert histogram[loss, parity] and histogram[0, len(dirty)]
    native = 0
    for decorated in (False, True):
        size, native_loss = native_scores(received, answer, decorated)
        assert size == (25 if decorated else 19) * len(rows)
        assert native_loss == loss
        native += size
    return Counter(instances=1, rows=len(rows), native=native, omitted=stats["omitted"],
                   wrong=stats["wrong"], ordinary_loss=loss, exhaustive_words=4096 * small)


def run():
    totals = Counter()
    for mask in range(16):
        dirty = {g for g in range(4) if mask & (1 << g)}
        totals.update(check_one(1, dirty, 2003 + mask, small=mask in (0, 7, 15)))
    for copies in (3, 5, 11):
        for seed in range(6):
            rng = Random(1109 * copies + seed)
            full = set(range(4 * copies))
            for dirty in (set(), full, {g for g in full if rng.randrange(3)}):
                totals.update(check_one(copies, dirty, rng.getrandbits(32)))
    assert totals["omitted"] > 0
    for seed in range(48):
        totals["pasch_differences"] += 64
        totals["incompatible_pasch_intercepts"] += sharp_pasch_bias(seed)
    return totals


if __name__ == "__main__":
    for name, count in run().items():
        print(name, count)
