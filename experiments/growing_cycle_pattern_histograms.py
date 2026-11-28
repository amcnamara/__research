"""Exact controls for cyclic pattern histograms on binary spin words."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
from math import comb, factorial, prod


def windows(word, length):
    cycle = word + word
    return [cycle[i:i+length] for i in range(len(word))]


def histogram(word, length):
    return tuple(sorted(Counter(windows(word, length)).items()))


def tree_count(root, counts):
    # Enumerate last-exit trees on these tiny examples. Edge multiplicities
    # count different labeled edges in an arborescence.
    destinations = defaultdict(Counter)
    for pattern, count in counts:
        destinations[pattern[:-1]][pattern[1:]] += count
    others = [v for v in destinations if v != root]
    total = 0
    for choices in product(*(destinations[v] for v in others)):
        successor = dict(zip(others, choices))
        for v in others:
            seen = set()
            while v != root and v not in seen:
                seen.add(v)
                v = successor[v]
            if v != root:
                break
        else:
            total += prod(destinations[v][successor[v]] for v in others)
    return total


def euler_count(counts):
    degrees = Counter()
    for pattern, count in counts:
        degrees[pattern[:-1]] += count
    ways = 0
    for root in degrees:
        ways += tree_count(root, counts) * prod(factorial(d-1+int(v == root)) for v,d in degrees.items())
    denominator = prod(factorial(c) for _,c in counts)
    assert ways % denominator == 0
    return ways // denominator


def max_packing(starts, n, r):
    # On a line, take the earliest equal-length interval. Try each possible
    # first interval to include cyclic packs crossing index zero.
    best = 0
    for first in starts:
        end = r
        total = 1
        for offset in sorted((i-first) % n for i in starts):
            if end <= offset <= n-r:
                end = offset+r
                total += 1
        best = max(best, total)
    return best


def reconstruction_controls():
    words = fibers = 0
    for n in range(4, 11):
        for r in range(1, n//2+1):
            classes = defaultdict(list)
            for word in product("01", repeat=n):
                w = "".join(word)
                classes[histogram(w,2*r)].append(w)
            for counts, members in classes.items():
                assert euler_count(counts) == len(members)
                fibers += 1
                for w in members:
                    short = windows(w,r)
                    multiplicity = Counter(short)
                    bad = set(i for i,s in enumerate(short) if multiplicity[s] > 1)
                    packing = max_packing(bad,n,r)
                    best = min(sum((start+j*r) % n in bad for j in range(n//r)) for start in range(n))
                    assert best*r <= len(bad) <= (2*r-1)*packing
                    assert len(members) <= n**(2+best)
                    if not bad:
                        assert len(members) <= n
                    words += 1
    return words, fibers


def arc_envelope(n, length):
    sep = length-1
    left_size = (n-2*sep)//2
    right_start = 2*sep+left_size
    assert left_size > 0 and right_start < n
    left_starts = list(range(sep+left_size))
    right_starts = list(range(sep+left_size,n))
    rows = []
    left_fibers, right_fibers = defaultdict(set), defaultdict(set)
    for word in product("01", repeat=n):
        w = "".join(word)
        all_patterns = windows(w,length)
        s = w[:sep] + w[sep+left_size:right_start]
        a = tuple(sorted(Counter(all_patterns[i] for i in left_starts).items()))
        b = tuple(sorted(Counter(all_patterns[i] for i in right_starts).items()))
        left = w[sep:sep+left_size]
        right = w[right_start:]
        left_fibers[s,a].add(left)
        right_fibers[s,b].add(right)
        rows.append((w,s,a,b,histogram(w,length)))
    nl = Counter(s for s,a in left_fibers)
    nr = Counter(s for s,b in right_fibers)
    cells = Counter((s,a,b) for w,s,a,b,h in rows)
    sizes = Counter(h for w,s,a,b,h in rows)
    d = 2**length
    multiplier = 2**(2*sep) * comb(len(left_starts)+d-1,d-1) * comb(len(right_starts)+d-1,d-1)
    total_ref = moment = expected_size = F(0)
    # Deliberately inhomogeneous positive cyclic two-state law.
    weights = {w: prod((i % 3 + 2 if bit == "1" else 3)
                       * (4 if bit == w[(i+1) % n] else 1) for i,bit in enumerate(w))
               for w,s,a,b,h in rows}
    total_physical = sum(weights.values())
    hist_mass = Counter()
    for w,s,a,b,h in rows:
        hist_mass[h] += weights[w]
    for w,s,a,b,h in rows:
        cell_size = len(left_fibers[s,a])*len(right_fibers[s,b])
        assert cell_size == cells[s,a,b] <= sizes[h]
        ref = F(1,2**(2*sep)*nl[s]*nr[s]*cell_size)
        assert F(1,sizes[h]) <= multiplier*ref
        total_ref += ref
        p = F(weights[w],total_physical)
        q = F(hist_mass[h],sizes[h]*total_physical)
        moment += p*p/q
        expected_size += p*sizes[h]
    assert total_ref == 1 and 1 <= moment <= expected_size
    return len(rows), moment


def equality_ranks():
    # A collection of disjoint sources may have arbitrarily overlapping
    # witnesses, including two-way cycles. Check the rank and the count.
    n = 6
    tested = 0
    for r in (1,2,3):
        for a in range(n):
            for b in range(a+1,n):
                source1 = {(a+i) % n for i in range(r)}
                source2 = {(b+i) % n for i in range(r)}
                if source1 & source2:
                    continue
                for c,d in product(range(n),repeat=2):
                    if a == c or b == d:
                        continue
                    edges = [((src+i) % n,(dst+i) % n) for src,dst in ((a,c),(b,d)) for i in range(r)]
                    survivors = sum(all(((w >> u) & 1) == ((w >> v) & 1) for u,v in edges)
                                    for w in range(1 << n))
                    assert survivors <= 2**(n-r)
                    tested += 1
    return tested


if __name__ == "__main__":
    words, fibers = reconstruction_controls()
    envelopes = 0
    for n,length in ((6,1),(7,2),(8,3),(9,3),(10,4)):
        covered, moment = arc_envelope(n,length)
        envelopes += covered
    witnesses = equality_ranks()
    print(f"Verified {words:,} rooted words and {fibers:,} exact Euler fiber counts.")
    print(f"Verified {envelopes:,} rectangular cells/word checks and {witnesses:,} repeated-interval constraints.")
    print(f"The inhomogeneous ten-site histogram proposal has C={float(moment):.8f}.")
