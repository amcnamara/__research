"""Compare residuals with all injections and independently count the three-group source."""
from collections import Counter
from functools import cache
from hashlib import sha256
from itertools import product, permutations
from math import comb, factorial, perm

from check_complete_ranked_public_words_from_shuffled_demand_clauses import lead
from check_public_addresses_from_disconnected_demands_with_paired_exclusions import source, score
from ranked_public_words_with_paired_destination_conflicts import (
    paired, signature, place_by_rank, Ranked, Selector,
)


def tiny():
    comparisons = orders = 0
    for r in range(4):
        n = 2*r+3
        shift = {i: (i^1 if i < 2*r else 2*r+(i-2*r+1) % 3) for i in range(n)}
        for lab in product(range(3), repeat=n):
            pos = {i for i in range(n) if lab[i] == 1}
            neg = {i for i in range(n) if lab[i] == 2}
            for mask in range(1 << r):
                k = mask.bit_count()
                if k > min(len(pos), len(neg)):
                    continue
                holes = [(2*i, 2*i+1) for i in range(r) if mask >> i & 1]
                words = sorted(list(zip(p, q, strict=True)) for p in permutations(pos, k)
                               for q in permutations(neg, k)
                               if all(x not in row and y not in row and shift[x] != y
                                      for x, y, row in zip(p, q, holes, strict=True)))
                assert paired(*signature(pos, neg, holes, shift)) == len(words)
                comparisons += 1
                if r < 3 or (mask == 7 and 0 not in lab):
                    for i, word in enumerate(words):
                        assert place_by_rank(pos, neg, holes, shift, i) == word
                        orders += 1
    print("Direct residuals and ranks", comparisons, orders, flush=True)


@cache
def separate(p, n, k, q, m, x, y):
    """Alternate inclusion-exclusion. Fill both sides' extra slots by dummy rows."""
    if x:
        return (separate(p, n, k, q, m, x-1, y)
                - 2*separate(p-1, n, k-1, q, m, x-1, y))
    if y:
        return (separate(p, n, k, q, m, x, y-1)
                - 2*separate(p, n-1, k-1, q, m, x, y-1))
    if m:
        return (separate(p, n, k, q, m-1, 0, 0)
                - separate(p-1, n, k-1, q-1, m-1, 0, 0)
                - separate(p, n-1, k-1, q-1, m-1, 0, 0)
                + 2*separate(p-1, n-1, k-1, q-1, m-1, 0, 0))
    return sum((-1)**s*comb(k, s)*perm(q, s)*factorial(p-s)*factorial(n-s)
               for s in range(min(k, q)+1))


def distinguish():
    totals = []
    holes = [(2*i, 2*i+1) for i in range(45)]
    shift = [i^1 for i in range(90)]+list(range(91, 103))+[90]
    for end in ((90,91,92,93), (90,92,94,96)):
        p = set(range(15)) | set(range(43, 58)) | set(range(73, 84)) | set(end)
        n = set(range(103))-p
        args = signature(p, n, holes, shift)
        assert args[:3]+args[4:] == (45, 58, 45, 3, 0, 19, 0, 23)
        full = paired(*args)
        alt = separate(45, 58, 45, args[3], 3, 19, 23)
        assert full*factorial(13) == alt
        totals.append(full)
        print('Selected shifts, exact pair count', args[3], full, flush=True)
    assert totals[0] > totals[1]


def internal(length, attached):
    """Positive total and split count on the internal two-site pairs."""
    for b in range(length+1):
        for m in range(length-b+1):
            if (2*b+m+attached) % 15 == 0:
                yield 2*b+m, m, comb(length, b)*comb(length-b, m)*2**m


def census(offset):
    """Independent on producer coordinates. Two joins, 13-cycle, local multinomials."""
    cycles = Counter((sum(x), sum(s > t for s, t in zip(x, x[1:]+x[:1])))
                     for x in product((0, 1), repeat=13))
    terms = Counter()
    total = 45+13*offset
    for a, b, c, d in product((0, 1), repeat=4):
        for (end, extra), cyc in cycles.items():
            for left, mid, last in product(internal(21, 2*offset+a), internal(14, b+c),
                                           internal(8, d+end)):
                if left[0]+mid[0]+last[0]+a+b+c+d+end != total:
                    continue
                m = left[1]+mid[1]+last[1]+(a != b)+(c != d)
                positive = (total-end-m)//2
                key = (total, 103-total, 45, m+extra, m, 0, positive, 0, 45-m-positive)
                terms[key] += left[2]*mid[2]*last[2]*cyc
    return sum(terms.values()), sum(count*paired(*key) for key, count in terms.items())


def check_words(offset):
    rows, names, src = source(offset, 3, 2 if offset == 0 else 1, 92783 if offset == 0 else 5976)
    solution = Ranked(rows)
    assert solution.factor == 2**1120*15**303
    assert (solution.received.count, solution.placements) == census(offset)
    assert solution.unrank(-1) is None and solution.unrank(solution.count) is None
    assert solution.count.bit_length() == 2807
    digest = sha256(str(solution.count).encode()).hexdigest()
    assert digest == '537c8c85c945089ea33509a426fde1a697e9a4e9f3c06612dea74f5785af0139'
    print('Sign, total placements, factor bits, count bits, decimal digest',
          offset, solution.placements, solution.factor.bit_length(),
          solution.count.bit_length(), digest, flush=True)
    bits, choices, words = [], [], []
    for rank in [0, 1, solution.factor, solution.count//2, solution.count-1]:
        w = solution.unrank(rank)
        bits.append(score(w, rows, names, src))
        choices.append(tuple(next(i for i, h in leaf.items() if w[abs(names[h])] != (names[h] < 0))
                             for leaf in src.leaves.values()))
        words.append(bytes(w[x] for x in range(1, src.n+1)))
    assert len(set(words)) == 5 and len(set(bits)) >= 3
    assert bits[0] == bits[1] == bits[2]
    assert choices[0] == choices[1] != choices[2]
    print('First, next, next placement, middle, last',
          [sha256(w).hexdigest()[:16] for w in words], flush=True)
    for sign, model in enumerate(solution.addresses(solution.count//2)):
        assert model.variables[2*src.n+sign] == 1
        assert all(model.variables[2*i+b] for i, b in enumerate(words[3]))
        print('Middle lead', offset, sign, model.labels, lead(model), flush=True)
    Selector.evaluate.cache_clear()
    return solution.count


def wrong():
    rows, _, _ = source(pin=1)
    solution = Ranked(rows)
    assert solution.count == 0 and solution.addresses(0) is None
    print('Wrong marker pin gives zero', flush=True)


if __name__ == '__main__':
    tiny()
    distinguish()
    assert check_words(0) == check_words(1)
    wrong()
