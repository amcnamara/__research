"""Named maximum-matchings along chains that visit two complete three-by-three blocks."""

from itertools import combinations, permutations

from shared_inversions_for_maximum_cardinality_matching import change_levels, three_table


def positions(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask -= bit


def named_word(local, rows, columns, stride=6):
    return sum(1 << (rows[i // len(columns)] * stride + columns[i % len(columns)])
               for i in positions(local))


def valid(word, graph, n, m):
    edges = tuple(positions(word))
    return (not word & ~graph
            and len({e // m for e in edges}) == len(edges)
            and len({e % m for e in edges}) == len(edges)
            and word < 1 << (n * m))


def binary_rank(words):
    basis = {}
    for word in words:
        while word:
            top = word.bit_length() - 1
            if top not in basis:
                basis[top] = word
                break
            word ^= basis[top]
    return len(basis)


def all_splits():
    all_sites = set(range(6))
    family = []
    for rows in combinations(range(6), 3):
        if rows[0] != 0:
            continue
        rest_rows = sorted(all_sites.difference(rows))
        for cols in combinations(range(6), 3):
            rest_cols = sorted(all_sites.difference(cols))
            components = ((rows, cols), (rest_rows, rest_cols))
            graph = sum(named_word(511, r, c) for r, c in components)
            word = sum(1 << (6 * i + j) for r, c in components for i, j in zip(r, c))
            assert graph.bit_count() == 18 and word.bit_count() == 6
            assert valid(word, graph, 6, 6)
            cross = ((1 << 36) - 1) ^ graph
            assert binary_rank((1 << (i // 6)) | (1 << (6 + i % 6))
                               for i in positions(cross)) == 10
            family.append((graph, word))
    assert len(set(graph for graph, _ in family)) == len(family) == 200
    return family


def cross_prefix(family, target):
    """Every deletion order to this target, recomputing the globally first compatible split."""
    all_edges = (1 << 36) - 1
    cross = tuple(positions(all_edges ^ family[target][0]))
    allows = [sum(1 << index for index, (graph, _) in enumerate(family) if not graph >> e & 1)
              for e in cross]
    count = 1 << len(cross)
    candidates = [(1 << len(family)) - 1] * count
    word_index = bytearray(count)
    height = bytearray(count)
    for deleted in range(1, count):
        low = deleted & -deleted
        remaining = candidates[deleted ^ low] & allows[low.bit_length() - 1]
        assert remaining >> target & 1
        candidates[deleted] = remaining
        first = (remaining & -remaining).bit_length() - 1
        word_index[deleted] = first
        word = family[first][1]
        best = 0
        bits = deleted
        while bits:
            bit = bits & -bits
            previous = deleted ^ bit
            parent_word = family[word_index[previous]][1]
            score = height[previous] + bool(word & ~parent_word)
            best = max(best, score)
            bits -= bit
        height[deleted] = best
    assert candidates[-1] == 1 << target and height[-1] <= 10
    # Recover one actual deletion order attaining the computed height.
    chain = []
    g = count - 1
    while g:
        for j in positions(g):
            parent = g ^ (1 << j)
            cost = bool(family[word_index[g]][1] & ~family[word_index[parent]][1])
            if height[g] == height[parent] + cost:
                chain.append(cross[j])
                g = parent
                break
        else:
            raise AssertionError("the maximum has no predecessor")
    graph = all_edges
    last = family[0][1]
    changes = 0
    for e in reversed(chain):
        graph ^= 1 << e
        word = next(word for split, word in family if not split & ~graph)
        assert valid(word, graph, 6, 6)
        changes += bool(word & ~last)
        last = word
    assert graph == family[target][0] and changes == height[-1]
    return target, count, len(cross) * count // 2, changes


def maximum_size(graph, n, m):
    """Reachable subsets of occupied columns after separately processing each row."""
    reachable = {0}
    for row in range(n):
        adjacent = (graph >> (row * m)) & ((1 << m) - 1)
        reachable |= {state | (1 << j) for state in reachable
                      for j in positions(adjacent & ~state)}
    return max(s.bit_count() for s in reachable)


# Priority among the thirty maximum-size words on a complete six-by-two graph.
# The singleton prescription is computed from the same fixed list.
TWO_COLUMN_PRIORITY = (
    2304, 96, 516, 36, 6, 288, 2052, 576, 2049, 66, 513, 72, 1026, 33, 264,
    1056, 528, 1536, 2064, 9, 132, 2112, 258, 24, 1032, 129, 18, 1152, 144, 384,
)


def two_column_price():
    full = (1 << 12) - 1
    pairs = {1 << (2 * i) | 1 << (2 * j + 1)
             for i in range(6) for j in range(6) if i != j}
    assert len(TWO_COLUMN_PRIORITY) == len(pairs) and set(TWO_COLUMN_PRIORITY) == pairs
    words = [next((w for w in TWO_COLUMN_PRIORITY if not w & ~g), 0)
             for g in range(full + 1)]
    boundary = {}
    seen = set()
    todo = [full]
    while todo:
        g = todo.pop()
        if g in seen:
            continue
        seen.add(g)
        for e in positions(words[g]):
            bit = 1 << e
            h = g ^ bit
            if words[h]:
                todo.append(h)
            else:
                survivor = words[g] ^ bit
                assert boundary.setdefault(h, survivor) == survivor
    for g, word in enumerate(words):
        if not word and g:
            words[g] = boundary.get(g, g & -g)
        assert valid(words[g], g, 6, 2) and words[g].bit_count() == maximum_size(g, 6, 2)
    levels = change_levels(words)
    assert (len(seen), len(boundary), levels[-1]) == (121, 54, 10)
    return len(words), len(seen), len(boundary), levels[-1]


def product_and_column_faces():
    local = three_table()
    local_heights = change_levels(local)
    assert local_heights[-1] == 7
    placed = []
    for offsets in (range(3), range(3, 6)):
        placed.append([(named_word(g, offsets, offsets), named_word(w, offsets, offsets))
                       for g, w in enumerate(local)])
    for g, w in enumerate(local):
        assert valid(w, g, 3, 3) and w.bit_count() == maximum_size(g, 3, 3)
    for ga, wa in placed[0]:
        for gb, wb in placed[1]:
            assert valid(wa | wb, ga | gb, 6, 6)
            assert (wa | wb).bit_count() == wa.bit_count() + wb.bit_count()
    # Inspect *all* allowable global optima on small second faces.
    face_instances = named = 0
    for n, a, b in ((3, 1, 2), (4, 2, 2), (4, 1, 3)):
        m = a + b
        fixed = sum(1 << (row * m + col) for row in range(n) for col in range(a))
        fresh = [row * m + col for row in range(n) for col in range(a, m)]
        graphs = [0]
        for e in fresh:
            graphs += [g | 1 << e for g in graphs]
        by_size = {}
        for size in range(m + 1):
            by_size[size] = [sum(1 << (row*m+col) for row, col in zip(rows, cols))
                             for cols in combinations(range(m), size)
                             for rows in permutations(range(n), size)]
        for raw, lifted in enumerate(graphs):
            k = maximum_size(raw, n, b)
            graph = fixed | lifted
            assert maximum_size(graph, n, m) == a + k
            for word in by_size[a+k]:
                if word & ~graph:
                    continue
                assert (word & fixed).bit_count() == a and (word & lifted).bit_count() == k
                named += 1
            face_instances += 1
    return len(local)**2, 2 * local_heights[-1], face_instances, named


if __name__ == "__main__":
    splits = all_splits()
    print("balanced unlabeled splits and ranks", len(splits), 10)
    for target in (0, 83, 199):
        print("target, prefix subsets, adjacent comparisons, exact decreases",
              cross_prefix(splits, target), flush=True)
    print("two-square products, decreases, rectangular faces, named maxima",
          product_and_column_faces(), flush=True)
    print("six-by-two graphs, reachable pair states, singleton entries, exact decreases",
          two_column_price())
