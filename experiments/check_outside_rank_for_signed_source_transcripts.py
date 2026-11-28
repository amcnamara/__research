"""Exact checks for the outside-column rank and coordinate transcript bounds."""

from collections import Counter, deque
from fractions import Fraction
from math import comb, inf

from affine_clause_projections import rank, syndrome


RHO = Fraction(3626, 6435)


def indices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length()-1
        mask ^= bit


def priority_mass(counts):
    n = len(counts)
    return sum(Fraction(count, n*comb(n-1, j)) for j, count in enumerate(counts))


def local_priority_check():
    # Root 12 has repair pairs (0,1) and (2,3). Each child has two private leaves.
    root = 1 << 12
    rows = [root | 3, root | 12] + [(1 << j) | (3 << (4+2*j)) for j in range(4)]
    one_round = [0] * 13
    two_rounds = [0] * 13
    for earlier in range(root):
        known = [bool(earlier & (1 << j)) for j in range(4)]
        available = [prior or (earlier >> (4+2*j)) & 3 == 3 for j, prior in enumerate(known)]
        recoverable = (available[0] and available[1]) or (available[2] and available[3])
        unknown_rows = [row & ~earlier for row in rows]
        assert recoverable == (rank(unknown_rows + [root]) == rank(unknown_rows))
        n = earlier.bit_count()
        one_round[n] += (known[0] and known[1]) or (known[2] and known[3])
        two_rounds[n] += recoverable
    assert priority_mass(one_round) == Fraction(7, 15)
    assert priority_mass(two_rounds) == RHO
    return sum(two_rounds), priority_mass(one_round), priority_mass(two_rounds)


def incidence_girth(rows, n):
    graph = [[] for _ in range(n+len(rows))]
    for i, row in enumerate(rows, start=n):
        for v in indices(row):
            graph[i].append(v)
            graph[v].append(i)
    best = inf
    for start in range(len(graph)):
        parent = {start: None}
        distance = {start: 0}
        queue = deque([start])
        while queue:
            v = queue.popleft()
            for w in graph[v]:
                if w not in parent:
                    parent[w] = v
                    distance[w] = distance[v]+1
                    queue.append(w)
                elif parent[v] != w:
                    best = min(best, 1+distance[w]+distance[v])
    return best


def petersen_controls():
    edges = ([(i, (i+1) % 5) for i in range(5)]
             + [(5+i, 5+(i+2) % 5) for i in range(5)]
             + [(i, 5+i) for i in range(5)])
    rows = [sum(1 << j for j, e in enumerate(edges) if i in e) for i in range(10)]
    n = len(edges)
    assert incidence_girth(rows, n) == 10
    # Deleting any columns retains their degree and cannot introduce a short cycle.
    ranks = [rank(row & cols for row in rows) for cols in range(1 << n)]
    assert ranks[-1] == 9
    assert all(r >= RHO*cols.bit_count() for cols, r in enumerate(ranks))
    # Compare the two-round estimate with exact unlimited reconstruction at every root.
    for j in range(n):
        bit = 1 << j
        counts = [0] * n
        for unknown, r in enumerate(ranks):
            if unknown & bit:
                counts[n-unknown.bit_count()] += r-ranks[unknown ^ bit]
        assert priority_mass(counts) == Fraction(3, 5)

    # Two Petersen blocks share column zero (degree four); it is an articulation.
    joined = rows + [(row & 1) | ((row & ~1) << 14) for row in rows]
    # Append a singleton equation to a separate copy, giving one degree-three column.
    summaries = []
    for bank, width in ((rows + [1], 15), (joined, 29)):
        degrees = Counter(v for row in bank for v in indices(row))
        assert len(degrees) == width and min(degrees.values()) >= 2
        assert max(degrees.values()) >= 3 and max(row.bit_count() for row in bank) <= 3
        assert incidence_girth(bank, width) == 10
        r = rank(bank)
        assert r >= RHO*width
        summaries.append((width, r))
    return len(ranks), ranks[-1], priority_mass(counts), summaries


def expansion_controls(rows, n):
    """H is the union of coefficient supports whose row sum lies in requested S."""
    combinations = [0]
    neighborhoods = [0]
    for row in rows:
        combinations += [c ^ row for c in combinations]
        neighborhoods += [c | row for c in neighborhoods]
    assert rank(rows) == len(rows)
    for h, union in enumerate(neighborhoods[1:], start=1):
        assert 8*union.bit_count() > 15*h.bit_count()
    ranks = []
    nonempty_outside = 0
    for observed in range(1 << n):
        supported = [i for i, word in enumerate(combinations) if not word & ~observed]
        dim = len(supported).bit_length()-1
        assert len(supported) == 1 << dim
        assert dim == rank(rows)-rank(row & ~observed for row in rows)
        union = 0
        for i in supported:
            union |= i
        outside = [rows[i] & ~observed for i in indices(union)]
        degrees = Counter(j for row in outside for j in indices(row))
        assert all(degree >= 2 for degree in degrees.values())
        assert rank(outside) >= RHO*len(degrees)
        assert dim == union.bit_count()-rank(outside)
        assert 15*dim <= 8*observed.bit_count()
        nonempty_outside += bool(degrees)
        ranks.append(dim)
    assert nonempty_outside
    return ranks, nonempty_outside


def adaptive_transcripts(rows, n, ranks, planted):
    """Query distinct old coordinates, changing addresses and stopping by their answers."""
    charge = syndrome(planted, rows)
    roots = [x for x in range(1 << n) if syndrome(x, rows) == charge]
    visits = Counter()
    leaf_mass = Fraction(0)
    by_depth = {}

    def visit(addresses, value, candidates):
        nonlocal leaf_mass
        depth = addresses.bit_count()
        actual = Fraction(len(candidates), len(roots))
        observed = list(indices(addresses))
        directions = rows + [1 << j for j in observed]
        augmented = [(row << 1) | ((charge >> i) & 1) for i, row in enumerate(rows)]
        augmented += [(2 << j) | ((value >> j) & 1) for j in observed]
        assert (rank(directions) == rank(augmented)) == bool(candidates)
        if not candidates:
            visits['impossible'] += 1
            return
        expected = Fraction(1, 1 << (depth-ranks[addresses]))
        assert actual == expected
        by_depth.setdefault(depth, set()).add(addresses)
        visits['viable'] += 1
        if depth == n or (depth >= 5 and value.bit_count() % 3 == 0):
            leaf_mass += actual
            return
        if depth == 0:
            pos = 1
        elif depth < 3:
            row = rows[(value >> 1) & 1]  # Both possible rows contain coordinate 1.
            pos = next(indices(row & ~addresses))
        else:
            remaining = list(indices(((1 << n)-1) ^ addresses))
            pos = remaining[value.bit_count() % len(remaining)]
        bit = 1 << pos
        assert not addresses & bit
        for answer in (0, 1):
            child = [x for x in candidates if bool(x & bit) == answer]
            visit(addresses | bit, value | (answer << pos), child)

    visit(0, 0, roots)
    assert leaf_mass == 1 and len(by_depth[2]) == 2 and visits['impossible']
    return visits


def support_and_transcript_checks():
    results = []
    for cycle in (False, True):
        h = 5
        core = h if cycle else h+1
        rows = [(1 << i) | (1 << ((i+1) % core)) | (1 << (core+i)) for i in range(h)]
        n = core+h
        assert incidence_girth(rows, n) == (10 if cycle else inf)
        ranks, nonempty = expansion_controls(rows, n)
        totals = Counter()
        for planted in (0, 0b101101, (1 << n)-1):
            totals.update(adaptive_transcripts(rows, n, ranks, planted))
        results.append((len(ranks), nonempty, totals['viable'], totals['impossible']))
    return results


if __name__ == '__main__':
    print('Forced local subsets and one-/two-round masses', local_priority_check())
    print('Petersen column subsets, rank, unlimited recovery and higher degrees', petersen_controls())
    print('Coordinate supports, nonempty restricted matrices and transcript atoms',
          support_and_transcript_checks())
