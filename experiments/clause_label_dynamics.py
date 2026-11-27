"""Exact raw and grouped clause-label kernels and low-temperature shell controls."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import prod


def parity(word):
    return word.bit_count() & 1


def packet_rows(kind, target):
    if kind == "equal":
        return [u for u in range(8) if parity(u & 3)]
    return [u for u in range(8) if (u & 1) != target]


def accumulate(intersections, labels):
    updated = Counter()
    for a, mass in intersections.items():
        for flat, coefficient in labels.items():
            updated[a & flat] += mass * coefficient
    return updated


def raw_packet(kind, target, word, offsets):
    # At a=1/2 use units of 1/32. Each mask may put extra matched
    # coefficients on its two halves, drawing that mass from the full flat.
    full = 255
    spaces = {full: 1}
    for forbidden in packet_rows(kind, target):
        labels = Counter({full: 16-sum(offsets)})
        for u, offset in enumerate(offsets, start=1):
            protective = parity(u & (word ^ forbidden))
            coeff = offset + 4*protective
            if coeff:
                flat = sum(1 << delta for delta in range(8) if not parity(delta & u))
                labels[flat] += coeff
                if u in (1, 2, 4) and protective:
                    assert coeff >= 4 and word != forbidden
        assert sum(labels.values()) == (16 if word == forbidden else 32)
        spaces = accumulate(spaces, labels)
    # Each local solution set is a subspace of displacement words. Private
    # fibers have constant size over its projected primary subspace.
    primaries = 2 if kind == "equal" else 1
    projected = Counter()
    for flat, mass in spaces.items():
        endpoints = {d % (1 << primaries) for d in range(8) if flat >> d & 1}
        key = sum(1 << e for e in endpoints)
        projected[key] += mass
    total = sum(projected.values())
    return {p: Fraction(w, total) for p, w in projected.items()}


def lookup_packets(offsets):
    packets = {}
    for kind, target, active in (("equal", 0, 2), ("pin", 0, 1), ("pin", 1, 1)):
        for word in range(8):
            dist = raw_packet(kind, target, word, offsets)
            key = (kind, target, word % (1 << active))
            assert packets.setdefault(key, dist) == dist
    return packets


def flatten_law(law):
    # Packet probabilities are dyadic at this a. Scale away the denominator
    # until the final conditional word draw.
    denom = max(p.denominator for p in law.values())
    assert all(denom % p.denominator == 0 for p in law.values())
    return {flat: int(prob*denom) for flat, prob in law.items()}


def lift_flat(n, sites, small_flat):
    out = 0
    for d in range(1 << n):
        small = sum((d >> v & 1) << i for i, v in enumerate(sites))
        if small_flat >> small & 1:
            out |= 1 << d
    return out


def kernel(n, edges, repetitions, target, raw=None):
    size = 1 << n
    laws = {}
    for edge in edges:
        for word in range(4):
            if raw is not None:
                law = flatten_law(raw["equal", 0, word])
            elif parity(word):
                law = {15: 1}
            else:
                law = {15: 1, 9: (1 << repetitions)-1}
            laws[edge, word] = {lift_flat(n, edge, flat): v for flat, v in law.items()}
    for v in range(n):
        for word in range(2):
            if raw is not None:
                law = flatten_law(raw["pin", target, word])
            elif word != target:
                law = {3: 1}
            else:
                law = {3: 1, 1: 1}
            laws[(v,), word] = {lift_flat(n, (v,), flat): w for flat, w in law.items()}

    rows = []
    for x in range(size):
        spaces = {(1 << size)-1: 1}
        for i, j in edges:
            word = (x >> i & 1) | ((x >> j & 1) << 1)
            for _ in range(repetitions if raw is not None else 1):
                spaces = accumulate(spaces, laws[(i, j), word])
        for v in range(n):
            spaces = accumulate(spaces, laws[(v,), x >> v & 1])
        nums = [0]*size
        for flat, weight in spaces.items():
            factor, remainder = divmod(size, flat.bit_count())
            assert remainder == 0
            for d in range(size):
                if flat >> d & 1:
                    nums[x ^ d] += factor*weight
        total = sum(nums)
        rows.append([Fraction(v, total) for v in nums])
    return rows


def cut_size(word, edges):
    return sum(((word >> u) ^ (word >> v)) & 1 for u, v in edges)


def score(word, n, edges, repetitions, target):
    correct = word if target else word ^ ((1 << n)-1)
    return repetitions*cut_size(word, edges) + n-correct.bit_count()


def check_kernels():
    n, repetitions, target = 4, 6, 1
    edges = list(combinations(range(n), 2))
    kernels = [kernel(n, edges, repetitions, target, lookup_packets(offsets))
               for offsets in ((0,)*7, (4, 2, 1, 0, 0, 0, 0))]
    kernels.append(kernel(n, edges, repetitions, target))
    weights = [Fraction(1, 2**score(x, n, edges, repetitions, target)) for x in range(16)]
    balance = 0
    for rows in kernels:
        for x, row in enumerate(rows):
            assert sum(row) == 1
            for y, value in enumerate(row):
                assert weights[x]*value == weights[y]*rows[y][x]
                balance += 1
    # Canonical labels are symmetric in the private dummies, so the kernel
    # on distinguished sites is exact here, even without tracking dummies.
    flips = [rows[0][-1] for rows in kernels]
    assert flips[2] > Fraction(49, 100) and all(0 < q < Fraction(1, 4096) for q in flips[:2])
    return balance, flips


def check_shells():
    n, h, repetitions = 8, 2, 8
    edges = list(product(range(4), range(4, 8)))
    a = Fraction(1, 4)
    weights = {}
    for x in range(1 << n):
        b = x.bit_count()
        if b <= n//2:
            assert cut_size(x, edges) >= h*b
        weights[x] = a**score(x, n, edges, repetitions, 1)
    shell = sum(w for x, w in weights.items() if n//8 <= x.bit_count() <= n//4)
    assert shell/weights[0] <= 2**n * a**((repetitions*h-1)*(n//8))
    wrong = sum(w for x, w in weights.items() if x.bit_count() <= n//4)
    assert wrong/sum(weights.values()) <= a**(n//2)
    for x, weight in weights.items():
        assert weight/weights[x ^ 255] == a**(n-2*x.bit_count())
    return len(weights), shell/weights[0]


def check_bonds():
    n, h, repetitions = 4, 2, 6
    edges = list(combinations(range(n), 2))
    probability_all_correct = 0
    checked = 0
    for closed in range(1 << len(edges)):
        k = closed.bit_count()
        words = [w for w in range(1 << n) if all(closed >> j & 1 or not (((w >> u) ^ (w >> v)) & 1)
                                                 for j, (u, v) in enumerate(edges))]
        # Open components color independently. A vertex phase is shared
        # exactly when all valid open-edge words agree there.
        patterns = {tuple(w >> v & 1 for w in words) for v in range(n)}
        components = [[v for v in range(n) if tuple(w >> v & 1 for w in words) == pattern]
                      for pattern in patterns]
        giant = max(components, key=len)
        if 2*k < h*n:
            assert len(giant) > n/2
            for word in words:
                if word >> giant[0] & 1:
                    assert score(word, n, edges, repetitions, 1) <= (repetitions+Fraction(2, h))*k
                    checked += 1
        skip = Fraction(1, 2**repetitions)
        probability_all_correct += skip**k*(1-skip)**(len(edges)-k)/len(words)
    return checked, probability_all_correct


if __name__ == "__main__":
    balance, flips = check_kernels()
    checked, grouped = check_bonds()
    assert grouped == flips[2]
    shell_words, shell_ratio = check_shells()
    print("Exact detailed-balance entries, shell configurations, certified grouped outcomes:",
          balance, shell_words, checked)
    print("One-step fully corrected probabilities, canonical raw / alternative raw / grouped:",
          *(f"{float(p):.8g}" for p in flips))
    print("Stationary 1/8-to-1/4 shell relative to wrong consensus:", f"{float(shell_ratio):.8g}")
