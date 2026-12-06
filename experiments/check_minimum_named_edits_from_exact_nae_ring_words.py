"""Independent boundary-distance and complete original-verifier checks."""

from collections import Counter, deque

from check_all_nae_ties_on_a_simple_five_use_sat_ring import CELL, parallel_majority_repair, source
from check_best_nae_optima_on_satisfiable_five_use_sat import majority_word, native_scores, reindex
from check_sat_loss_at_five_row_junctions import literal_masks, loss
from minimum_named_edits_to_pass_on_simple_sat_rings import best_center_and_pass, closest_pass, frozen_pass, received_cells


def failed_rows(rows, word):
    return tuple(j for j, row in enumerate(rows)
                 if all(((word >> (abs(lit)-1)) & 1) != (lit > 0) for lit in row))


def open_prices():
    rows = list(CELL)
    rows[5] = (10, -2, -4)
    failed = [failed_rows(rows, word) for word in range(1024)]
    perfect = [word for word, bad in enumerate(failed) if not bad]
    tied = {}
    counts = Counter()
    for head in (0, 1):
        for tail in (0, 1):
            words = [x for x in range(1024) if (x & 1, x >> 9) == (head, tail)]
            best = min(len(failed[x]) + len(failed[x ^ 1023]) for x in words)
            assert best == 2
            for x in words:
                if len(failed[x]) + len(failed[x ^ 1023]) != best:
                    continue
                assert len(failed[x]) == 1 and 5 not in failed[x]
                frozen = min((x ^ y).bit_count() for y in perfect if not ((x ^ y) & 513))
                relaxed = min(((x ^ y) & 511).bit_count() for y in perfect)
                tied[x] = relaxed, frozen
                counts[head, tail, frozen] += 1
    assert len(tied) == 78
    assert {x >> 9 & 1 for x, (_, d) in tied.items() if d > 4} == {0}
    assert all(x & 1 for x, (_, d) in tied.items() if d > 4)
    assert all(min(pair[1], tied[x ^ 1023][1]) <= 3 for x, pair in tied.items())
    for x, d, opposite in ((108, 1, 1), (114, 3, 3), (370, 4, 2)):
        assert tied[x] == (d, d) and tied[x ^ 1023] == (opposite, opposite)
    print("fixed-boundary distances 1..5 in order 00,01,10,11",
          [[counts[a, b, j] for j in range(1, 6)] for a in (0, 1) for b in (0, 1)])
    print("reachable homes, best/worst centers", len(tied),
          [(x, tied[x], tied[x ^ 1023]) for x in (108, 114, 370)])
    return tied


def improving_sweep(rows, word):
    gains = Counter()
    for row in rows:
        true = [lit for lit in row if ((word >> (abs(lit)-1)) & 1) == (lit > 0)]
        if not true:
            gains.update(map(abs, row))
        elif len(true) == 1:
            gains[abs(true[0])] -= 1
    return word ^ sum(1 << (v - 1) for v, g in gains.items() if g > 0)


def cube_distances():
    # Two independent home price tables enumerate all 2^18 named words.
    rows = source(2)
    local = list(CELL)
    local[5] = (10, -2, -4)
    costs = [len(failed_rows(local, x)) for x in range(1024)]
    prices = bytearray(1 << 18)
    for word in range(len(prices)):
        first, second = word & 511, word >> 9
        prices[word] = costs[first | ((second & 1) << 9)] + costs[second | ((first & 1) << 9)]
    distance = bytearray([255]) * len(prices)
    queue = deque()
    for word, price in enumerate(prices):
        if price < 2:
            distance[word] = 0
            queue.append(word)
    while queue:
        word = queue.popleft()
        for j in range(18):
            neighbor = word ^ (1 << j)
            if distance[neighbor] == 255:
                distance[neighbor] = distance[word] + 1
                queue.append(neighbor)
    cells = received_cells(rows)
    histogram = Counter()
    shortcut = 0
    for x, price in enumerate(prices):
        other = x ^ (len(prices)-1)
        if price + prices[other] != 4:
            continue
        cost, result, reference = closest_pass(cells, x, allow_complement=False)
        assert (cost, reference) == (distance[x], x)
        assert (x ^ result).bit_count() == cost and prices[result] < 2
        a, b = x & 511, x >> 9
        frozen = min(min((q ^ c).bit_count() for q in range(512) if
                         not ((q ^ c) & 1) and costs[q | ((next_word & 1) << 9)] == 0)
                     for c, next_word in ((a, b), (b, a)))
        shortcut += cost < frozen
        histogram[distance[x], min(distance[x], distance[other])] += 1
    assert sum(histogram.values()) == 1546 and shortcut == 77
    assert closest_pass(cells, 23149, False)[:2] == (2, 23276)
    assert frozen_pass(cells, 23149, False)[0] == 3
    print("all two-cell ties, fixed/free distances; strict improvement over freezing", histogram, shortcut)


def named_controls(k):
    rows, transport = reindex(source(k), 406060 + k)
    masks = literal_masks(rows)
    cells = received_cells(rows)
    assert len(cells) == k
    d = k // 16 + 1
    measured = {}
    words = {}
    opposite = (1 << (9*k))-1
    for x, oriented, free_cost in ((108, 1, 1), (114, 3, 3), (370, 4, 2)):
        center = transport(sum(x << (9*j) for j in range(k)))
        assert loss(masks, center) == loss(masks, center ^ opposite) == k
        measured[x] = []
        for allowed, expected in ((False, oriented), (True, free_cost)):
            cost, word, reference = closest_pass(cells, center, allow_complement=allowed)
            assert cost == expected * d == (word ^ reference).bit_count()
            assert reference in (center, center ^ opposite)
            assert loss(masks, word) == k - d
            words[f"{x} allow complement {allowed}"] = (word, k-d)
            frozen_cost, local_word, _ = frozen_pass(cells, center, allow_complement=allowed)
            if k > 1:
                assert frozen_cost == cost
            assert loss(masks, local_word) == k-d
            words[f"{x} frozen {allowed}"] = (local_word, k-d)
            measured[x].append(cost)
        if x == 114:
            assert all(improving_sweep(rows, y) == y for y in (center, center ^ opposite))
            words["stalled optimizer"] = (center, k)
            words["stalled complement"] = (center ^ opposite, k)
    chosen, amended = best_center_and_pass(cells)
    assert (chosen ^ amended).bit_count() == d
    assert loss(masks, chosen ^ opposite) == k
    words["received best tie"] = (chosen, k)
    words["received minimum edit"] = (amended, k-d)
    majority = majority_word(rows)
    repaired = parallel_majority_repair(rows)
    assert improving_sweep(rows, majority) == repaired
    words["received majority"] = (majority, k)
    words["repaired majority"] = (repaired, 0)
    assert (majority ^ repaired).bit_count() == k
    print("original cells, strict required savings, exact oriented/unoriented edits", k, d, measured)
    native_scores(rows, words, k)


if __name__ == "__main__":
    open_prices()
    cube_distances()
    for size in (1, 2, 16, 64):
        named_controls(size)
