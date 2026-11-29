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


def incidence_profile(rows, n):
    """Girth and component count after discarding isolated nodes."""
    graph = [[] for _ in range(n+len(rows))]
    for i, row in enumerate(rows, start=n):
        for v in indices(row):
            graph[i].append(v)
            graph[v].append(i)
    best = inf
    reached = set()
    components = 0
    for start in range(len(graph)):
        if not graph[start]:
            continue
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
        if start not in reached:
            components += 1
            reached.update(distance)
    return best, components


def petersen_controls():
    edges = ([(i, (i+1) % 5) for i in range(5)]
             + [(5+i, 5+(i+2) % 5) for i in range(5)]
             + [(i, 5+i) for i in range(5)])
    rows = [sum(1 << j for j, e in enumerate(edges) if i in e) for i in range(10)]
    n = len(edges)
    assert incidence_profile(rows, n) == (10, 1)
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
        assert incidence_profile(bank, width) == (10, 1)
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
    union_profiles = [incidence_profile([rows[i] for i in indices(h)], n)
                      for h in range(len(combinations))]
    forest = Counter()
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
        girth, components = union_profiles[union]
        if girth == inf:
            neighbors = neighborhoods[union]
            outside_columns = neighbors & ~observed
            subset = outside_columns
            while subset:
                assert any((row & subset).bit_count() == 1 for row in outside)
                forest['leaf_subsets'] += 1
                subset = (subset-1) & outside_columns
            o = outside_columns.bit_count()
            a = (observed & ~neighbors).bit_count()
            t = observed.bit_count()
            assert rank(outside) == o
            assert neighbors.bit_count() == 2*union.bit_count() + components
            assert 2*(t-dim)-t == a + components + o
            forest['supports'] += 1
            forest['disconnected'] += components > 1
            forest['outside'] += o > 0
        nonempty_outside += bool(degrees)
        ranks.append(dim)
    assert nonempty_outside
    assert forest['disconnected'] and forest['outside']
    return ranks, nonempty_outside, forest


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


def loose_triples(h, cycle=False):
    core = h if cycle else h+1
    return [(1 << i) | (1 << ((i+1) % core)) | (1 << (core+i)) for i in range(h)]


def support_and_transcript_checks():
    results = []
    forest = Counter()
    for cycle in (False, True):
        h = 5
        rows = loose_triples(h, cycle)
        n = max(rows).bit_length()
        girth, components = incidence_profile(rows, n)
        assert girth == (10 if cycle else inf) and components == 1
        ranks, nonempty, checks = expansion_controls(rows, n)
        forest.update(checks)
        for t in range(1, n+1):
            if 8*t >= 3*girth:
                continue
            best = max(r for s, r in enumerate(ranks) if s.bit_count() == t)
            assert best == (t-1)//2
            # One site suffices as the zero-row starting interval for t=1 or 2.
            observed = 1
            for row in rows[:best]:
                observed |= row
            if t % 2 == 0:
                observed |= 1 << next(indices(((1 << n)-1) ^ observed))
            assert observed.bit_count() == t and ranks[observed] == best
            forest['exact_size_maxima'] += 1
        totals = Counter()
        for planted in (0, 0b101101, (1 << n)-1):
            totals.update(adaptive_transcripts(rows, n, ranks, planted))
        results.append((len(ranks), nonempty, totals['viable'], totals['impossible']))
    return results, forest


def growing_path_extrema():
    result = []
    for j in (1, 2, 4, 8, 16, 64, 256):
        rows = loose_triples(j+2)
        observed = 0
        for row in rows[:j]:
            observed |= row
        # The last two rows have distinct private sites outside either observation.
        for extra in (0, 1 << (j+1)):
            sites = observed | extra
            t = sites.bit_count()
            r = rank(rows)-rank(row & ~sites for row in rows)
            assert t == 2*j+1+bool(extra) and r == j == (t-1)//2
            result.append((t, r))
    return result


if __name__ == '__main__':
    print('Forced local subsets and one-/two-round masses', local_priority_check())
    print('Petersen column subsets, rank, unlimited recovery and higher degrees', petersen_controls())
    supports, forest = support_and_transcript_checks()
    print('Coordinate supports, nonempty restricted matrices and transcript atoms', supports)
    print('Forest rank identities, leaf subsets and exact maxima by size', dict(forest))
    print('Queried sites and attained rank on growing loose paths', growing_path_extrema())
