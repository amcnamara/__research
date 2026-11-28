"""Balanced matching gauges, overlapping signed neighborhoods, and exits after local sign-derived flips."""

from collections import deque
from fractions import Fraction
from math import prod
from random import Random

from sampler_local_views import bit, clause_fails, signed_clauses
from unsigned_raw_move_menus import failures, graph_matchings


def paired_word(seed, half):
    return seed | (((1 << half)-1 ^ seed) << half)


def local_rules(side, radius):
    half = side**2
    matchings = graph_matchings(side)
    edges = [edge for matching in matchings for edge in matching]
    neighbors = [dict() for _ in range(2*half)]
    for index, (u, v) in enumerate(edges):
        neighbors[u][v] = index
        neighbors[v][u] = index
    rules = []
    for root in range(2*half):
        paths = {root: ()}
        frontier = [root]
        local_edges = set()
        for _ in range(radius+1):
            following = []
            for v in frontier:
                for w, index in neighbors[v].items():
                    local_edges.add(index)
                    if w not in paths:
                        paths[w] = paths[v]+(index,)
                        following.append(w)
            frontier = following
        rules.append((paths[min(paths)], tuple(sorted(local_edges))))
    return edges, rules


def masks(hidden, edges, rules):
    signs = [bit(hidden, u)^bit(hidden, v) for u, v in edges]
    anchor = majority = parity = 0
    for v, (path, local) in enumerate(rules):
        anchor |= (sum(signs[i] for i in path) % 2) << v
        total = sum(signs[i] for i in local)
        majority |= int(2*total >= len(local)+(v % 2)) << v
        parity |= ((total+v) % 2) << v
    return anchor, majority, parity


def conditional_majorant(table, n, load):
    def means(rows):
        return [1+Fraction(2*sum(bit(w, v) for w in rows), 3*len(rows)) for v in range(n)]

    parents = [(table, means(table), Fraction(1))]
    root_product = prod(parents[0][1])
    checks = 0
    for _ in range(4):
        after = []
        for rows, previous, bound in parents:
            multipliers = []
            for child in (rows[::2], rows[1::2]):
                values = means(child)
                ratios = [v/u for v, u in zip(values, previous)]
                assert sum(r != 1 for r in ratios) <= load
                factor = 1+sum(r-1 for r in ratios)/load
                assert prod(values) <= root_product*(bound*factor)**load
                after.append((child, values, bound*factor))
                multipliers.append(factor)
                checks += 1
            assert sum(multipliers) == 2
        parents = after
    return checks


def gauge_table_controls():
    comparisons = 0
    fair_bits = 0
    updates = 0
    for side, radius in ((2, 0), (3, 0), (3, 1)):
        half, n = side**2, 2*side**2
        edges, rules = local_rules(side, radius)
        uses = [set() for _ in range(half)]
        for v, (_, local) in enumerate(rules):
            uses[v % half].add(v)
            for i in local:
                for w in edges[i]:
                    uses[w % half].add(v)
        load = max(map(len, uses))
        tables = [[], [], []]
        losses = []
        for seed in range(1 << half):
            h = paired_word(seed, half)
            assert h.bit_count() == half
            complement = paired_word(seed ^ ((1 << half)-1), half)
            words = masks(h, edges, rules)
            assert words == masks(complement, edges, rules)
            for tab, word in zip(tables, words):
                tab.append(h^word)
            losses.append(sum(bit(h, i)^bit(h, j) for i, j in edges))
        assert 2*sum(losses) >= 5*n*len(losses)
        for tab in tables:
            updates += conditional_majorant(tab, n, load)
            for v in range(n):
                assert 2*sum(bit(w, v) for w in tab) == len(tab)
                fair_bits += 1
            for length in range(min(4, half)+1):
                for prefix in range(1 << length):
                    rows = tab[prefix::1 << length]
                    for direction in (0, 1):
                        # The read-load Holder bound, raised to an integer
                        # power, for exact conditional exponential moments.
                        scores = [n-w.bit_count() if direction else w.bit_count() for w in rows]
                        mgf = Fraction(sum(1 << s for s in scores), len(rows))
                        upper = Fraction(1)
                        for v in range(n):
                            ones = sum(bit(w, v)^direction for w in rows)
                            upper *= Fraction(len(rows)+((1 << load)-1)*ones, len(rows))
                        assert mgf**load <= upper
                        comparisons += 1
        # Beyond the graph diameter, one common anchor orients all positions.
        all_edges, full = local_rules(side, n)
        assert all((paired_word(z, half)^masks(paired_word(z, half), all_edges, full)[0]).bit_count() in (0, n)
                   for z in range(1 << half))
    return fair_bits, comparisons, updates


def physical_exits():
    side = 8
    half, n = side**2, 2*side**2
    matchings = graph_matchings(side)
    edges, near = local_rules(side, 0)
    _, farther = local_rules(side, 1)
    rng = Random(91312)
    for attempt in range(1, 10001):
        hidden = paired_word(rng.getrandbits(half), half)
        library = list(masks(hidden, edges, near)+masks(hidden, edges, farther))
        library += [1 << v for v in range(6)]
        if 16*failures(hidden, 0, matchings) < 39*n:
            continue
        if all(3*n <= 8*(hidden^word).bit_count() <= 5*n for word in library):
            break
    else:
        raise AssertionError("no finite witness for the test library")
    clauses = tuple(signed_clauses(edges, hidden))
    interior, exits = {0}, set()
    queue = deque([0])
    while queue:
        x = queue.popleft()
        assert 4*sum(clause_fails(x, c) for c in clauses) >= 9*n
        for a in library:
            y = x^a
            if 48*y.bit_count() >= n:
                exits.add(y)
            elif y not in interior:
                interior.add(y)
                queue.append(y)
    for y in exits:
        distance = (hidden^y).bit_count()
        assert n <= 3*distance <= 2*n
        assert 5*sum(clause_fails(y, c) for c in clauses) >= n
    return attempt, len(interior), len(exits), len(library)


def shell_constants():
    assert Fraction(257, 256)**64 < 2
    passive = Fraction(88, 48)-Fraction(11, 16)-Fraction(1, 64)
    active = Fraction(95, 5)-1-11-Fraction(11, 16)
    assert passive > 1 and active > 6
    assert Fraction(71, 10)**2 > 50
    assert Fraction(39, 16)-Fraction(9, 48) == Fraction(9, 4)
    assert Fraction(3, 8)-Fraction(1, 48) >= Fraction(1, 3)
    return passive, active


if __name__ == "__main__":
    coordinates, moments, updates = gauge_table_controls()
    attempts, interior, exits, library = physical_exits()
    passive, active = shell_constants()
    print(f"Verified {coordinates} fair coordinate marginals, {moments} exact conditional moment bounds "
          f"and {updates} rational derandomization updates.")
    print(f"The 128-site signed library of {library} masks has {interior} reachable inner words "
          f"and {exits} distinct first exits. Found the gauge in {attempts} trials.")
    print(f"Passive and active shell exponents are at least {passive} and {active} per raw site.")
