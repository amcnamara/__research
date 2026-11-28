"""Exact controls for physical error counts and adaptive sign reads on a path."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
from math import comb, prod


def gates(left, right, sign, selectors, z):
    trailing = right ^ sign
    weight = F(0)
    for private in product(range(2), repeat=2):
        cost = 0
        for front, tail, tau, gate in zip((1-left, left), (trailing, 1-trailing),
                                         selectors, private):
            cost += gate != (tau & (1-front))
            cost += gate and not tail
        weight += z**cost
    return weight


def path_control():
    comparisons = 0
    for z in (F(1, 3), F(1, 8), F(1, 128)):
        base = (1+z)*(1+z**2)
        t = 2*z/(1+z**2)
        p = 2*z/(1+z)**2
        edge_table = {}
        for a, b, h, t0, t1 in product(range(2), repeat=5):
            wall = a ^ b ^ h
            # When violated, exactly one padded implication has a false tail.
            active_gate = t0 if b ^ h == 0 else t1
            literal = gates(a, b, h, (t0, t1), z)
            assert literal == base * t**(active_gate*wall)
            if t0 == t1 == 1:
                edge_table[a, b, h] = literal
        for n in range(1, 6):
            for signs in product(range(2), repeat=n):
                counts = defaultdict(F)
                for spins in product(range(2), repeat=n+1):
                    edges = tuple(zip(spins, spins[1:], signs))
                    cost = sum(a ^ b ^ h for a, b, h in edges)
                    counts[cost] += prod(edge_table[edge] for edge in edges)
                total = sum(counts.values())
                assert total == 2*(1+z)**(3*n)
                for j, mass in counts.items():
                    assert mass/total == comb(n, j)*p**j*(1-p)**(n-j)
                    comparisons += 1
    return comparisons


def square_edges(side):
    edges = []
    for i, j in product(range(side), repeat=2):
        for a, b in (((i+2*j) % side, j), ((i+2*j+1) % side, j),
                     (i, (j+2*i) % side), (i, (j+2*i+1) % side)):
            if (a, b) != (i, j):
                edges.append((side*i+j, side*a+b))
    return edges


def boundary(word, edges):
    return sum(((word >> a) ^ (word >> b)) & 1 for a, b in edges)


def minority_control():
    subsets = records = 0
    for side in range(2, 10):
        edges = square_edges(side)
        n = side**2
        degree = Counter(i for edge in edges for i in edge)
        assert len(degree) == n and min(degree.values()) >= 4 and max(degree.values()) <= 8
        left = side//2
        assert boundary((1 << (left*side))-1, edges) == 4*left*(side-left)
        if side > 3:
            continue
        adjacency = [0]*n
        for a, b in edges:
            adjacency[a] |= 1 << b
            adjacency[b] |= 1 << a
        z = F(1, 8192)
        rooted = [F(1) for _ in range(n)]
        all_sets = F(0)
        for mask in range(1 << n):
            size = mask.bit_count()
            if 2*size > n:
                continue
            exponent = 15*boundary(mask, edges)-5*size
            assert exponent >= size and (size != 1 or exponent >= 2)
            all_sets += z**exponent
            subsets += 1
            if not mask:
                continue
            reached = 0
            stack = mask & -mask
            while stack:
                bit = stack & -stack
                stack ^= bit
                reached |= bit
                stack |= adjacency[bit.bit_length()-1] & mask & ~reached
            if reached == mask:
                root = (mask & -mask).bit_length()-1
                rooted[root] += z**exponent
                records += 1
        global_bound = 1+z**2+64*z**2/(1-64*z)
        assert all_sets <= prod(rooted) <= global_bound**n
        assert global_bound <= 1+66*z**2
    return subsets, records


def all_selector_control():
    # One literal path edge has two source pins and two gate selectors.
    edges = square_edges(2)
    z = F(1, 16)
    multiplier = 15
    checked = 0
    for sign, a, b in product(range(2), repeat=3):
        masses = {}
        for tau in product(range(2), repeat=4):
            mask = sum(bit << i for i, bit in enumerate(tau))
            cost = multiplier*boundary(mask, edges) + (1-tau[0])*a + (1-tau[1])*b
            rewards = prod(1+z**(1-bit) for bit in tau)
            masses[mask] = z**cost * rewards * gates(a, b, sign, tau[2:], z)
        for mask, value in masses.items():
            major = 15 if mask.bit_count() > 2 else 0
            minority = mask ^ major
            cost = multiplier*boundary(minority, edges)-5*minority.bit_count()
            assert value <= masses[major] * z**cost
            checked += 1
    return checked


def query_control():
    n, reads = 7, 4
    k = n-reads
    transcript_checks = 0
    for seed in range(12):
        by_transcript = defaultdict(Counter)
        total_errors = Counter()
        for signing in range(1 << n):
            pending = list(range(n))
            revealed = []
            checksum = seed
            for _ in range(reads):
                i = pending.pop(checksum % len(pending))
                bit = (signing >> i) & 1
                revealed.append((i, bit))
                checksum = 3*checksum + i + 2*bit + 1
            prediction = (13*checksum + 7*seed) & ((1 << n)-1)
            error = signing ^ prediction
            unseen = sum((error >> i) & 1 for i in pending)
            by_transcript[tuple(revealed)][unseen] += 1
            total_errors[error.bit_count()] += 1
        for hist in by_transcript.values():
            assert [hist[i] for i in range(k+1)] == [comb(k, i) for i in range(k+1)]
            transcript_checks += 1
        for cut in range(n+1):
            actual = F(sum(nh for j, nh in total_errors.items() if j <= cut), 2**n)
            bound = F(sum(comb(k, i) for i in range(min(cut, k)+1)), 2**k)
            assert actual <= bound
    return transcript_checks


def constants():
    scale = F(601, 600)
    lam = F(1, 2**96)
    assert scale**6 >= F(101, 100)
    assert 2 / (1+lam)**2 > F(199, 100)
    assert F(1, 100) + 264*scale**2*lam < F(51, 10000)*F(199, 100)
    assert (F(9, 8)-scale)**2 / (F(9, 8)+scale) > F(7, 1000)
    assert (1-F(7, 8))**2 / (2*scale) > F(7, 1000)
    assert F(7, 1000)-F(51, 10000) > F(1, 1000)
    assert 66*(scale*lam)**2 + 2*scale*lam < F(1, 6)


if __name__ == "__main__":
    layers = path_control()
    sets, records = minority_control()
    selectors = all_selector_control()
    transcripts = query_control()
    constants()
    print(f"Verified {layers} signed active layers and {selectors} literal all-selector comparisons.")
    print(f"Verified {sets} minority sets, {records} connected records, and eight selector half cuts.")
    print(f"Verified {transcripts} adaptive transcripts and both physical Chernoff constants.")
