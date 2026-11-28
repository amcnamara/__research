"""Check selector expansion, reused block conditionals and the giant-block upper bound."""

from collections import Counter
from fractions import Fraction
from itertools import product

from sampler_local_views import mgg_edges


def crossing_matching(edges, labels, distinct_blocks):
    neighbors = [set() for _ in labels]
    for i, j in edges:
        neighbors[i].add(j)
        neighbors[j].add(i)
    blocked = set()
    used_labels = set()
    matching = []
    for i, j in edges:
        if i in blocked or j in blocked or labels[i] == labels[j]:
            continue
        if distinct_blocks and (labels[i] in used_labels or labels[j] in used_labels):
            continue
        matching.append((i, j))
        used_labels.update((labels[i], labels[j]))
        blocked.update(neighbors[i] | neighbors[j] | {i, j})
    partners = {i: j for a, b in matching for i, j in ((a, b), (b, a))}
    assert all(neighbors[i].intersection(partners) == {j} for i, j in partners.items())
    if distinct_blocks:
        assert len(used_labels) == 2 * len(matching)
    return len(matching)


def check_partitions():
    cases = []
    for side in (5, 8, 16, 32):
        size = side**2
        edges = mgg_edges(side)
        partitions = [
            list(range(size)), [v // side for v in range(size)],
            [v % 2 for v in range(size)], [v >= size//2 for v in range(size)],
            [v >= size-1 for v in range(size)], [0]*size,
        ]
        for labels in partitions:
            largest = max(Counter(labels).values())
            cut = sum(labels[i] != labels[j] for i, j in edges)
            matched = crossing_matching(edges, labels, False)
            disjoint = crossing_matching(edges, labels, True)
            assert 40 * cut >= 9 * min(size, 2*(size-largest))
            assert 144 * matched >= cut
            assert (144 + 16*largest) * disjoint >= cut
            cases.append((size, largest, cut, matched, disjoint))
    return cases


def check_reused_blocks():
    # Both blocks participate in every pair. In each block the high bit is an
    # outside observation, and the other four bits form the matched endpoints.
    pairs = 4
    words = range(1 << (pairs+1))
    left = [0 if v.bit_count() % 3 == 1 or v & 3 == 3 else 1+v%7 for v in words]
    right = [0 if v.bit_count() % 4 == 0 else 1+(v*v)%11 for v in words]
    reached = dead = 0
    for length in range(pairs):
        mask = (1 << pairs) | ((1 << length)-1)
        tables = {}
        for a, b in product(words, repeat=2):
            key = (a & mask, b & mask)
            cells = tables.setdefault(key, [0]*4)
            outcome = 2*((a >> length) & 1) + ((b >> length) & 1)
            cells[outcome] += left[a]*right[b]
        for p00, p01, p10, p11 in tables.values():
            assert p00*p11 == p01*p10
            if p00+p01+p10+p11:
                reached += 1
            else:
                dead += 1
    assert reached and dead

    # A physical-pair surrogate has probabilities (4,1,1,4)/10. Compare the
    # whole affinity directly, even though the proposal correlates entire sides.
    for count in range(1, 7):
        size = 1 << count
        options = [[1]*size, [1+(v*v)%5 for v in range(size)],
                   [1+(v%7) if v.bit_count()%2 == 0 else 0 for v in range(size)]]
        for a, b in product(options, repeat=2):
            total = sum(2**(count-(u^v).bit_count()) * a[u]*b[v]
                        for u, v in product(range(size), repeat=2))
            norm = sum(n*n for n in a) * sum(n*n for n in b)
            assert total**2 <= 9**count * norm
            if a == options[0] and b == options[0]:
                assert total**2 == 9**count * norm
    return reached, dead


def check_largest_block_upper():
    # A nonuniform proposal for the source is shared by both sides of the estimate.
    px = [Fraction(1, 3), Fraction(2, 3)]
    qx = [Fraction(3, 5), Fraction(2, 5)]
    source_moment = sum(p*p/q for p, q in zip(px, qx))
    checks = 0
    for n in range(2, 9):
        size = 1 << n
        for m in range(n):
            cut = (1 << (n-m))-1
            physical_moment = 0
            for x in (0, 1):
                masses = [1+((1+x)*i*i+3*i)%17 for i in range(size)]
                total = sum(masses)
                giant = Counter()
                for word, mass in enumerate(masses):
                    giant[word & cut] += mass
                for word, mass in enumerate(masses):
                    p = px[x]*mass/total
                    q = qx[x]*giant[word & cut]/(total * (1 << m))
                    physical_moment += p*p/q
            assert source_moment <= physical_moment <= (1 << m) * source_moment
            checks += 1
    return checks


if __name__ == "__main__":
    cases = check_partitions()
    print(f"Checked {len(cases)} partitions with both matching rules.")
    n, largest, cut, reused, disjoint = cases[-4]
    print(f"{n} sites, largest block {largest}: {cut} crossing edges, {reused} induced pairs,"
          f" disjoint-label matching size {disjoint}.")
    reached, dead = check_reused_blocks()
    print(f"Reused blocks: {reached} positive and {dead} impossible prefixes, 54 whole-law affinity comparisons.")
    print(f"Verified {check_largest_block_upper()} giant-block moment comparisons with nonexact source proposals.")
