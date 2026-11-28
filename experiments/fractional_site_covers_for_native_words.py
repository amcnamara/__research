"""Exact local-word and finite lamplighter checks for fractional site partitions."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from random import Random


def partial(block, row):
    return bool(block & row) and not row <= block


def round_cover(rows, weights, num_sites):
    assert all(sum(w for block, w in weights.items() if site in block) == 1
               for site in range(num_sites))
    values = []
    for row in rows:
        hit = sum(w for block, w in weights.items() if block & row)
        cut = sum(w for block, w in weights.items() if partial(block, row))
        values.append((cut, cut / hit))
    bound = sum(a for a, _ in values)
    uncovered = set(range(num_sites))
    partition = []
    active = list(range(len(rows)))
    cut_count = 0
    while uncovered:
        current = sum(values[i][1] for i in active)
        for block in weights:
            part = uncovered & block
            if not part:
                continue
            later = [i for i in active if not part & rows[i]]
            cuts = sum(partial(part, rows[i]) for i in active)
            if cuts + sum(values[i][1] for i in later) <= current:
                cut_count += cuts
                partition.append(tuple(sorted(part)))
                uncovered.difference_update(part)
                active = later
                break
        else:
            raise AssertionError("no improving covering set")
    assert sum(not any(row <= set(b) for b in partition) for row in rows) == cut_count
    assert cut_count <= sum(q for _, q in values) <= bound
    return partition, cut_count, bound


def word_control(rng, n):
    all_scopes = list(combinations(range(n), 3))
    chosen = rng.sample(all_scopes, min(len(all_scopes), 2*n))
    rows = list(map(frozenset, chosen))
    signs = [tuple(rng.randrange(2) for _ in row) for row in chosen]

    def failures(word, indices):
        return sum(len({word[i] ^ s for i, s in zip(chosen[j], signs[j])}) == 1 for j in indices)

    weights = Counter()
    for _ in range(4):
        order = rng.sample(range(n), n)
        for j in range(0, n, 3):
            weights[frozenset(order[j:j+3])] += F(1, 4)
    parts, cuts, objective = round_cover(rows, weights, n)
    original_opt = min(failures(w, range(len(rows))) for w in product(range(2), repeat=n))
    word = [0] * n
    for part in parts:
        indices = [j for j, row in enumerate(rows) if row <= set(part)]
        options = list(product(range(2), repeat=len(part)))
        def local_score(bits):
            for i, bit in zip(part, bits):
                word[i] = bit
            return failures(word, indices)
        local_score(min(options, key=local_score))
    # For the short controls enumerate orientations, and also verify the average bound.
    scores = []
    for flips in product(range(2), repeat=len(parts)):
        trial = word.copy()
        for part, bit in zip(parts, flips):
            for i in part:
                trial[i] ^= bit
        scores.append(failures(trial, range(len(rows))))
    assert min(scores) <= F(sum(scores), len(scores)) <= original_opt + F(cuts, 2)
    assert min(scores) <= original_opt + objective / 2
    # Pinning crossers splits the *exact* optimum into independent small problems.
    crossing = [j for j, row in enumerate(rows) if not any(row <= set(part) for part in parts)]
    boundary = sorted(set().union(*(rows[j] for j in crossing)))
    pinned_opt = len(rows) + 1
    pin_value = {0: len(parts) % 2}
    for bits in product(range(2), repeat=len(boundary)):
        pins = dict(zip(boundary, bits))
        if any(i in pins and pins[i] != bit for i, bit in pin_value.items()):
            continue
        pins.update(pin_value)
        fixed_word = dict(pins)
        total = failures(fixed_word, crossing)
        for part in parts:
            free = [i for i in part if i not in pins]
            indices = [j for j, row in enumerate(rows) if row <= set(part)]
            local_min = len(indices) + 1
            for values in product(range(2), repeat=len(free)):
                fixed_word.update(zip(free, values))
                local_min = min(local_min, failures(fixed_word, indices))
            total += local_min
        pinned_opt = min(pinned_opt, total)
    assert pinned_opt == min(failures(w, range(len(rows))) for w in product(range(2), repeat=n)
                             if all(w[i] == bit for i, bit in pin_value.items()))
    return len(scores)


def rotate(x, distance, m):
    distance %= m
    return ((x << distance) | (x >> (m-distance))) & ((1 << m)-1)


def finite_group(m, r, quotient):
    # Apply a group element on the left to a sheet. A quotient modulo the
    # all-lamps toggle is one finite action with nontrivial stabilizers.
    all_lamps = (1 << m)-1
    def canonical(lamps):
        return min(lamps, lamps ^ all_lamps) if quotient else lamps
    group = [(x, t) for x in range(1 << m) if canonical(x) == x for t in range(m)]
    def act(g, s):
        a, i = g
        b, j = s
        return canonical(a ^ rotate(b, i, m)), (i+j) % m
    center_index = {s:i for i, s in enumerate(group)}
    folner = [(x, t) for x in range(1 << r) for t in range(r)]
    labels = {s:Counter(act(g, s) for g in folner) for s in group}
    supports = defaultdict(dict)
    for s in group:
        for u, count in labels[s].items():
            supports[u][s] = count
    weights = Counter()
    for counts in supports.values():
        last = 0
        for count in sorted(set(counts.values())):
            block = frozenset(3*center_index[s]+v for s, multiplicity in counts.items()
                              if multiplicity >= count for v in range(3))
            assert len(block) <= 3*len(folner)
            weights[block] += F(count-last, len(folner))
            last = count
    rows = []
    cost = 0
    for s in group:
        for g in ((0, 0), (1, 0), (0, 1)):
            t = act(g, s)
            diff = sum(abs(labels[t][u] - labels[s][u]) for u in labels[s].keys() | labels[t].keys())
            assert F(diff, 2*len(folner)) <= (F(1, r) if g == (0, 1) else 0)
            cost += F(diff, len(folner))
            rows.append(frozenset((3*center_index[t], 3*center_index[s]+1, 3*center_index[s]+2)))
    parts, cuts, objective = round_cover(rows, weights, 3*len(group))
    assert objective == cost <= F(6*len(rows), r)
    assert max(map(len, parts)) <= 3*len(folner)
    return len(rows), cuts


if __name__ == "__main__":
    rng = Random(8197)
    score_count = sum(word_control(rng, n) for n in range(4, 9) for _ in range(10))
    finite = [finite_group(m, r, quotient) for m, r in [(3, 2), (4, 2), (4, 3)]
              for quotient in (False, True)]
    print("Signed orientation comparisons and exact pinned optima:", score_count, 50)
    print("Regular and quotient lamplighter covers (clauses, actual cuts):", finite)
