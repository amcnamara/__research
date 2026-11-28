"""Exact cyclic histogram envelopes and conditional cross-cut covariance controls."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
from math import comb

from check_supplied_cycle_order import table
from joined_pairwise_source import bit


def partials(n, length):
    s = length-1
    starts = (0, n//2)
    separator = tuple(i for j in starts for i in range(j, j+s))
    left = tuple(range(s, starts[1]))
    right = tuple(range(starts[1]+s, n))
    assert left and right
    windows = [tuple((i+j) % n for j in range(length)) for i in range(n)]
    left_windows = [w for w in windows if set(w).intersection(left)]
    right_windows = [w for w in windows if set(w).intersection(right)]
    assert len(left_windows)+len(right_windows) == n and not set(left_windows).intersection(right_windows)
    left_types, right_types = defaultdict(dict), defaultdict(dict)
    fibers, records = Counter(), []

    def counts(word, subset):
        return tuple(sorted(Counter(tuple(word[i] for i in window) for window in subset).items()))

    for word in product(range(2), repeat=n):
        exposed = tuple(word[i] for i in separator)
        x, y = tuple(word[i] for i in left), tuple(word[i] for i in right)
        a, b = counts(word, left_windows), counts(word, right_windows)
        for store, key, value in ((left_types, x, a), (right_types, y, b)):
            assert store[exposed].get(key, value) == value
            store[exposed][key] = value
        whole = counts(word, windows)
        assert Counter(dict(a))+Counter(dict(b)) == Counter(dict(whole))
        fibers[whole] += 1
        records.append((exposed, a, b, whole))
    left_classes = {s: Counter(words.values()) for s, words in left_types.items()}
    right_classes = {s: Counter(words.values()) for s, words in right_types.items()}
    q0_mass = 0
    d = 2**length
    K = 2**len(separator)*comb(len(left_windows)+d-1, d-1)*comb(len(right_windows)+d-1, d-1)
    largest = F(0)
    for exposed, a, b, whole in records:
        l, r = left_classes[exposed], right_classes[exposed]
        assert l[a]*r[b] <= fibers[whole]
        q0 = F(1, 2**len(separator)*len(l)*len(r)*l[a]*r[b])
        q0_mass += q0
        ratio = F(1, fibers[whole])/q0
        assert ratio <= 2**len(separator)*len(l)*len(r) <= K
        largest = max(largest, ratio)
    assert q0_mass == 1
    return len(records), largest


def conditioned_pair_tables():
    count = 0
    for q in (2, 3, 7):
        rows = {s: table(s, q) for s in range(512)}
        for z in range(2):
            for futures in ((0,), (1,), (0, 1)):
                weights = [sum(row[x+4*z]*(3 if bit(s, 3) != bit(s, 7) else 1)*(2+f*(1+bit(s, 5)))
                               for f in futures for s, row in rows.items() if s.bit_count()+1+f < 11)
                           for x in range(4)]
                assert weights[0]*weights[3] > weights[1]*weights[2]
                count += 1
    return count


def prefix_products():
    bits = (0, 1)
    checked = 0
    for sep in bits:
        # Each side has two coupled bits. The separator changes both laws.
        left = {(x, t): 1+2*x+t+7*x*t+sep*(x+t) for x, t in product(bits, repeat=2)}
        right = {(y, w): 3+y+5*w+11*y*w+sep*y for y, w in product(bits, repeat=2)}
        for left_pin, right_pin in product((None, 0, 1), repeat=2):
            pair = [sum(left[x, t]*right[y, w] for t, w in product(bits, repeat=2)
                        if left_pin in (None, t) and right_pin in (None, w))
                    for x, y in product(bits, repeat=2)]
            assert pair[0]*pair[3] == pair[1]*pair[2]
            checked += 1
    return checked


if __name__ == "__main__":
    controls = [partials(n, ell) for n in (7, 8, 10, 12)
                for ell in range(1, min(4, n//2)+1)]
    print(f"Verified {sum(t[0] for t in controls):,} indexed histogram atoms "
          f"across {len(controls)} cut/window choices. Largest pointwise ratio {max(t[1] for t in controls)}.")
    print(f"Verified {conditioned_pair_tables()} physical pair tables with the third bit pinned "
          f"and {prefix_products()} exact cut-product conditionals.")
