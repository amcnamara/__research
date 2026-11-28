"""Check minimum printed NAE-face loss after pinning every site used over twice."""

from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, product
from math import inf


def face_loss(blocks, word):
    """Count monochromatic triples directly in the original four-face blocks."""
    losses = 0
    for block in blocks:
        values = [word[abs(lit)] * (1 if lit > 0 else -1) for lit in block]
        losses += sum(a == b == c for a, b, c in combinations(values, 3))
    return losses


def matching_word(blocks, pins):
    neighbors = []
    mandatory = 0

    def vertex(required=False):
        nonlocal mandatory
        idx = len(neighbors)
        neighbors.append([])
        if required:
            mandatory |= 1 << idx
        return idx

    def edge(u, v, cost=0):
        neighbors[u].append((v, cost))
        neighbors[v].append((u, cost))

    ends = defaultdict(list)
    slots = set()
    baseline = 0
    for block in blocks:
        pinned_positive = 0
        tokens = []
        for lit in block:
            site = abs(lit)
            sign = 1 if lit > 0 else -1
            if site in pins:
                pinned_positive += pins[site] == sign
            else:
                token = vertex(required=True)
                tokens.append(token)
                ends[site].append((token, sign))
        offset = pinned_positive - 2
        baseline += offset ** 2
        for j in range(1, len(tokens) + 1):
            slot = vertex()
            slots.add(slot)
            cost = (offset + j) ** 2 - (offset + j - 1) ** 2
            for token in tokens:
                edge(token, slot, cost)

    for incidences in ends.values():
        if len(incidences) == 1:
            edge(incidences[0][0], vertex())
            continue
        (left, left_sign), (right, right_sign) = incidences
        if left_sign == right_sign:
            edge(left, right)
        else:
            center = vertex(required=True)
            edge(left, center)
            edge(right, center)

    # This subset DP is an independent exact oracle for the tiny matching graphs.
    # Every edge touches a mandatory vertex, including all negative-cost edges.
    @lru_cache(None)
    def minimum(available):
        required = available & mandatory
        if not required:
            return 0
        u = (required & -required).bit_length() - 1
        rest = available ^ (1 << u)
        return min((cost + minimum(rest ^ (1 << v))
                    for v, cost in neighbors[u] if rest & (1 << v)), default=inf)

    available = (1 << len(neighbors)) - 1
    optimum = baseline + minimum(available)
    assert optimum < inf
    partners = {}
    while available & mandatory:
        required = available & mandatory
        u = (required & -required).bit_length() - 1
        rest = available ^ (1 << u)
        for v, cost in neighbors[u]:
            if rest & (1 << v) and minimum(available) == cost + minimum(rest ^ (1 << v)):
                partners[u], partners[v] = v, u
                available = rest ^ (1 << v)
                break
        else:
            raise AssertionError("failed to recover a minimum covering matching")
    minimum.cache_clear()
    word = dict(pins)
    for site, incidences in ends.items():
        values = {sign if partners[token] in slots else -sign for token, sign in incidences}
        assert len(values) == 1
        word[site] = values.pop()
    assert face_loss(blocks, word) == optimum
    return optimum, word


def test_fixture(blocks):
    degrees = Counter(abs(lit) for block in blocks for lit in block)
    sites = sorted(degrees)
    assert all(len(set(map(abs, block))) == 4 for block in blocks)
    words = [dict(zip(sites, signs)) for signs in product((-1, 1), repeat=len(sites))]
    losses = [face_loss(blocks, word) for word in words]
    perfect = [word for word, loss in zip(words, losses) if loss == 0]
    high = {site for site in sites if degrees[site] > 2}
    counts = Counter()
    for size in range(len(high), len(sites) + 1):
        for pinned in combinations(sites, size):
            if not high.issubset(pinned):
                continue
            expected = {}
            for word, loss in zip(words, losses):
                projected = tuple(word[site] for site in pinned)
                expected[projected] = min(expected.get(projected, inf), loss)
            for signs, best in expected.items():
                pins = dict(zip(pinned, signs))
                optimum, word = matching_word(blocks, pins)
                assert all(word[site] == value for site, value in pins.items())
                assert optimum == best
                counts["optima"] += 1
                if perfect:
                    errors = min(sum(degrees[s] for s in pinned if ref[s] != pins[s])
                                 for ref in perfect)
                    assert optimum <= 2 * errors
                    counts["budgets"] += 1
                    counts["tight_positive"] += bool(errors and optimum == 2 * errors)
                    counts["wrong_high_only"] += bool(high == set(pinned) and errors)
    return counts


def bad_split_tours():
    total = 0
    for size in (5, 7, 16):
        blocks = []
        splits = []
        for i in range(size):
            for j in range(3):
                a = i + 1
                b = size + (i + j) % size + 1
                c = 2 * size + (i + 2 * j) % size + 1
                private = 3 * size + 3 * i + j + 1
                blocks.append((a, b, c, private))
                splits.append((a, b, c)[j])
        public = range(1, 3 * size + 1)
        assert sorted(splits) == list(public)
        assert all(len(set(first) & set(second)) <= 1 for first, second in combinations(blocks, 2))
        witness = {site: 1 if size < site <= 3 * size else -1 for site in range(1, 6 * size + 1)}
        assert face_loss(blocks, witness) == 0
        votes = Counter()
        for block, single in zip(blocks, splits):
            values = [1 if site != single else -1 for site in block[:3]]
            assert sum(values + [-1]) == 0
            votes.update(dict(zip(block[:3], values)))
        assert all(votes[site] == 1 for site in public)
        # Private sites occur once, so their two-option minima add exactly.
        assert sum(min(face_loss([row], {**dict.fromkeys(row[:3], 1), row[3]: sign})
                       for sign in (-1, 1)) for row in blocks) == len(blocks)
        total += len(blocks)
    print(f"{total} blocks in three connected controls: perfect split, majority completion loss 1/4.")


if __name__ == "__main__":
    fixtures = [
        [(1, 2, -3, -4)],  # All free sites are singletons. Also attains the loss bound.
        [(1, 2, 3, 4), (1, 2, 3, -4)],  # Closed component, unavoidable defect.
        [(1, 2, -3, 4), (1, 2, 3, -5), (-1, 4, 5, -6)],  # Both signs and a singleton.
        [(1, 2, 3, 4), (1, 2, 3, 5), (1, 2, 3, 6)],  # Wrong high-only pins cost 3.
    ]
    totals = Counter()
    for blocks in fixtures:
        totals.update(test_fixture(blocks))
    assert totals["tight_positive"] and totals["wrong_high_only"]
    print(f"{len(fixtures)} signed fixtures, {totals['optima']} pinned matching optima "
          f"and decoded words equal to physical exhaustive search; {totals['budgets']} "
          f"perfect-word error bounds, {totals['tight_positive']} tight at positive loss, "
          f"{totals['wrong_high_only']} infeasible high-site-only predictions.")
    bad_split_tours()
