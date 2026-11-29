"""Verify permutation covering, the exact locality lattice, and the rare-clique control."""

from fractions import Fraction
from itertools import combinations, permutations
from math import ceil, comb, isqrt, log, perm
from random import Random

from active_cut_certificates_on_clique_inputs import graph_families
from clique_permissions_on_a_three_occurrence_cover import PermissionHost


def edge_map(order):
    edges = list(combinations(range(len(order)), 2))
    position = dict(zip(edges, range(len(edges))))
    return [position[tuple(sorted((order[u], order[v])))] for u,v in edges]


def move(mask, image):
    return sum(1 << new for old,new in enumerate(image) if mask >> old & 1)


def cover_checks():
    positive, negative = graph_families(6, 3)
    good = set(positive[:2])
    maps = [edge_map(p) for p in permutations(range(6))]
    destinations = [[move(u, image) for u in positive] for image in maps]
    support = [[i for i,v in enumerate(row) if v in good] for row in destinations]
    raw_cover = []
    missing = set(range(len(positive)))
    for j, vertices in enumerate(support):
        if missing.intersection(vertices):
            raw_cover.append(j)
            missing.difference_update(vertices)
        if not missing:
            break

    def owners(order):
        result = {}
        for j in order:
            for index in support[j]:
                result.setdefault(index, (j, destinations[j][index]))
        assert len(result) == len(positive)
        return result

    initial = owners(raw_cover)
    expensive = max(good, key=lambda u: sum(v == u for _,v in initial.values()))
    targets = frozenset(negative[:3])
    price = Fraction(len(targets), len(good)*len(negative))

    def num_hits(choices):
        return sum(len(targets) for _,u in choices.values() if u == expensive)

    denom = len(positive)*len(negative)
    assert Fraction(num_hits(initial), denom) > Fraction(1,16) >= price
    uncovered = set(range(len(positive)))
    backup = []
    while uncovered:
        best = max(range(len(maps)), key=lambda j: len(uncovered.intersection(support[j])))
        backup.append(best)
        uncovered.difference_update(support[best])
    p = Fraction(len(good), len(positive))
    assert len(backup) <= ceil((1+log(len(positive)))/p)
    trials = ceil(log(2*len(positive)*len(good)*len(negative))/p)
    # A fixed list has all positives covered, and the actual uniform pair cost meets the mean.
    rng = Random(2303)
    for _ in range(200):
        chosen = owners([rng.randrange(len(maps)) for _ in range(trials)] + backup)
        if Fraction(num_hits(chosen), denom) <= price:
            break
    else:
        raise AssertionError("finite control did not find an affordable cover")
    # The selected positive uses one copy. Every negative blocks all copies in the OR.
    literal_pairs = sum(dest == expensive and move(v, maps[j]) in targets
                        for j,dest in chosen.values() for v in negative)
    assert literal_pairs == num_hits(chosen)
    assert all({move(v,image) for v in negative} == set(negative) for image in maps)
    return len(maps), len(backup), trials, num_hits(initial), literal_pairs, denom, price


def lattice_checks():
    checks = 0
    for u in range(1, 13):
        for g in range(1, u+1):
            for v in range(1, 10):
                for numerator in range(g*v+1):
                    conditional = Fraction(numerator, g*v)
                    next_count = (numerator*u)//g + 1
                    gap = Fraction(next_count, u*v) - conditional
                    assert gap >= Fraction(1, u*g*v)
                    checks += 1
    return checks


def rainbow_probability(n, colors, sites):
    if not (1 <= sites <= n and 1 <= colors <= n):
        raise ValueError("inconsistent coloring parameters")
    if sites > colors:
        return Fraction(0)
    onto = sum((-1)**j * comb(colors,j)*(colors-j)**n for j in range(colors+1))
    extensions = sum((-1)**j * comb(colors-sites,j)*(colors-j)**(n-sites)
                     for j in range(colors-sites+1))
    return Fraction(perm(colors,sites)*extensions, onto)


def rainbow_checks():
    comparisons = 0
    for n in range(3, 9):
        for colors in range(2, min(5, n)):
            _, graphs = graph_families(n, colors+1) if colors+1 < n else ([], [])
            if not graphs:
                continue
            edges = list(combinations(range(n), 2))
            for size in range(1, colors+2):
                required = sum(1 << i for i,(_,b) in enumerate(edges) if b < size)
                want = Fraction(sum(required & ~g == 0 for g in graphs), len(graphs))
                assert rainbow_probability(n,colors,size) == want
                comparisons += len(graphs)
    prices = []
    for k in (16, 24, 32):
        n = k**4
        ell = 1 + isqrt(8*(k-1))
        if (ell-1)**2 < 8*(k-1):
            ell += 1
        assert ell <= k-1
        # Conditioned onto has probability at least one half; rational product bounds suffice.
        r = k-1
        iid = Fraction(perm(r,ell), r**ell)
        assert n >= r*r and 2*r*(r-1)**(r*r) < r**(r*r)
        assert 2*iid < Fraction(1,16)
        good = Fraction(comb(k,ell),comb(n,ell))
        prices.append((k,ell, (good.denominator//good.numerator).bit_length()-1))
    return comparisons, prices


def rare_selector():
    # Inspect every input on six vertices. Use a triangle as a zero-collision pointed subset.
    n,k = 6,3
    positive, negative = graph_families(n,k)
    edge_total = comb(n,2)
    b = comb(k,2)
    marked = positive[0]
    counts = {label: 0 for label in ("first", "second", "neither")}
    for x in range(1 << edge_total):
        contains = marked & ~x == 0
        thin1 = x.bit_count() <= b
        thin2 = x.bit_count() <= b+1 and not contains
        answer = (contains and thin1) or thin2
        assert answer == (x.bit_count() <= b + int(not contains))
        if x in positive:
            assert answer
            counts["first" if contains else "second"] += 1
        if x in negative:
            assert not answer
            counts["neither"] += 1
    assert counts == {"first": 1, "second": 19, "neither": 31}
    assert not any(marked & ~v == 0 for v in negative)
    return 1 << edge_total, counts


def physical_permutations():
    host = PermissionHost(6, 3)
    positives, negatives = graph_families(6,3)
    original = 0
    for order in ((4,3,2,1,0,5), (3,2,0,5,4,1), (1,2,3,4,5,0)):
        image = edge_map(order)
        for graph in positives + negatives:
            rotated = move(graph,image)
            packets = list(host.printed_permissions([(rotated >> i) & 1 for i in range(len(image))]))
            for i,j in enumerate(image):
                clause = packets[8*j+7]
                assert clause[0] == -host.permissions[j] and (clause[1] < 0) == (graph >> i & 1)
                original += 1
        vertices = {order[i]+1 for i in (0,2,5)}
        word = host.lift(vertices)
        assert all(any(word[abs(v)] ^ (v < 0) for v in clause) for clause in host.clauses)
    return original, 3*len(host.clauses)


if __name__ == "__main__":
    print("permutations, backup, prefix, biased and selected costs, denominator, partial mean",
          cover_checks(), flush=True)
    print("exact conditional-to-full lattice gaps", lattice_checks(), flush=True)
    print("conditioned-coloring comparisons and rare-clique budgets", rainbow_checks(), flush=True)
    print("two-threshold control", rare_selector(), flush=True)
    print("permuted permission signs and full lifted rows", physical_permutations())
