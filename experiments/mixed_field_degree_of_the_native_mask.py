"""Exhaust the grouped release section, its visible support, and Boolean branch guards."""

from collections import Counter
from itertools import product
from math import comb


def xor_trace(a, b, full):
    t = full ^ (a | b)
    u = full ^ (a | t)
    v = full ^ (b | t)
    z = full ^ (u | v)
    return (t, u, v, z, full ^ z)


def grouped_sections(hard=3, copies=2):
    # Boolean functions on all hard assignments are packed into integers.
    size = 1 << hard
    full = (1 << size) - 1
    vars_ = [sum(1 << x for x in range(size) if x >> i & 1) for i in range(hard)]
    single_site_tables = {0, full, *vars_, *(full ^ val for val in vars_)}
    total = 0
    hist = Counter()
    classes = 1 << (copies + 1)
    for blocks in product(range(classes), repeat=hard):
        unmatched = [i for i, b in enumerate(blocks) if b == 1]
        hist[len(unmatched)] += 1
        for restricted in product((0, 1), repeat=len(unmatched)):
            pins = dict(zip(unmatched, restricted))
            for start in (0, full):
                prefix = start
                for i, block in enumerate(blocks):
                    val = full * pins[i] if i in pins else vars_[i]
                    chosen = next((j for j in range(1, copies + 1) if block >> j & 1), None)
                    for j in range(copies + 1):
                        witness = val if j == 0 or (block & 1 and j == chosen) else 0
                        term = witness if (block >> j) & 1 else 0
                        gates = xor_trace(prefix, term, full)
                        assert set(gates) <= single_site_tables
                        assert gates[-1] == prefix ^ term
                        prefix = gates[-1]
                    assert prefix in (0, full)
                for terminal in range(1, 1 << hard):
                    pivot = terminal & -terminal
                    for requested in (0, full):
                        tail = pivot if requested != prefix else 0
                        assert prefix ^ (full * ((terminal & tail).bit_count() % 2)) == requested
                        total += 1
    assert hist == {r: comb(hard, r) * (classes - 1)**(hard-r) for r in range(hard+1)}
    print(f"{total} grouped sections at both output bits, including every Boolean branch;"
          " each NOR wire has at most one unpinned hard input.")


def minimum_support():
    count = 0
    for p, d in ((2, 1), (2, 2), (3, 1), (3, 2), (5, 1), (7, 1)):
        terms = [mask for mask in range(8) if mask.bit_count() <= d]
        tests = [[j for j, t in enumerate(terms) if x & t == t] for x in range(8)]
        least = 8
        for coefficients in product(range(p), repeat=len(terms)):
            if not any(coefficients):
                continue
            weight = sum(bool(sum(coefficients[j] for j in test) % p) for test in tests)
            assert weight >= 1 << (3-d)
            least = min(least, weight)
            count += 1
        assert least == 1 << (3-d)
    print(f"{count} nonzero multilinear polynomials meet the Boolean-cube support bound.")


def branch_indicators():
    checked = 0
    n = 4
    for p in (2, 3, 5, 7):
        for mask, word in product(range(1 << n), repeat=2):
            partition = 0
            for rho in range(1 << n):
                if rho & ~mask:
                    continue
                guard = int(word & mask == rho)
                partition = (partition + guard) % p
                restricted = (word & ~mask) | rho
                for term in range(1 << n):
                    assert guard * int(word & term == term) == guard * int(restricted & term == term)
                checked += 1
            assert partition == 1
    print(f"{checked} guarded-branch values across four characteristics recombine to one.")


if __name__ == "__main__":
    grouped_sections()
    minimum_support()
    branch_indicators()
