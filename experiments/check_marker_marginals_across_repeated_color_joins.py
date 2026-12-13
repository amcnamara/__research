"""Independent labelled subsets and a collision at a shared-color interface.

Inputs are the recovered triples, before any physical sign convention. This
does not identify a partition of an unlabelled physical instance.
"""
from collections import Counter
from itertools import combinations, product

from check_both_marker_sectors_in_shared_color_joins import ring, small_program
from linear_positive_triples_on_a_programmable_prism import Split, linear, sorted_row
from shared_color_completions_at_the_prism_marker import SharedColorTable


def indices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def direct_subsets(edges, marker, projected):
    # Distinguish shores with identical identifiers. Each bit in a row names
    # one occurrence, even on parallel edges with the same triple of labels.
    rows = {}
    for e, triple in enumerate(edges):
        for shore, label in enumerate(triple[:2 if projected else 3]):
            key = shore, label
            rows[key] = rows.get(key, 0) | (1 << e)
    engine = SharedColorTable(edges, marker, projected=projected)
    assert set(engine.names) == rows.keys()
    visited = survivors = keys = 0
    for side in range(1 << len(edges)):
        internal, cut = [], []
        for name, row in rows.items():
            if row & side and row & ~side:
                cut.append((row, 1 << engine.names[name]))
            elif row & side:
                internal.append(row)
        reference = Counter()
        subset = side
        while True:
            visited += 1
            if (all((row & subset).bit_count() == 1 for row in internal)
                    and all((row & subset).bit_count() <= 1 for row, _ in cut)):
                used = sum(bit for row, bit in cut if row & subset)
                reference[subset >> marker & 1, used] += 1
                survivors += 1
            if not subset:
                break
            subset = (subset-1) & side
        keys += len(reference)
        table = engine.table(reversed(tuple(indices(side))))
        assert table.boundary == sum(bit for _, bit in cut)
        assert table.edges == side and table.counts == reference
    assert visited == 3 ** len(edges)
    return visited, survivors, keys


def twelves():
    totals = Counter()
    for no, projected in product((False, True), repeat=2):
        edges, marker, old = small_program(no)
        assert not linear(old.rows) and linear(old.program.circuit().clauses)
        totals.update(dict(enumerate(direct_subsets(edges, marker, projected))))
        test = SharedColorTable(edges, marker, projected=projected)
        expected = (6, 8) if projected else (1, 0 if no else 2)
        for side in ((9,), (0, 4), (2, 8, 9, 11), (1, 3, 5, 7, 9, 11)):
            assert test.join(side) == expected
    # Even identical triples do not identify a labelled edge.
    assert direct_subsets(((0, 0, 0),)*3, 1, False)[0] == 27
    return tuple(totals[i] for i in range(3))


LEFT = ((0, 3, 1), (1, 2, 2), (2, 1, 5), (3, 0, 2),
        (0, 0, 5), (1, 1, 0), (2, 3, 4), (3, 2, 3),
        (0, 1, 4), (1, 0, 4), (2, 2, 0), (3, 3, 5))
RELAY = ((0, 0, 0), (0, 3, 1), (0, 4, 2), (1, 0, 2), (1, 1, 3),
         (1, 4, 1), (2, 0, 4), (2, 1, 5), (2, 2, 2), (3, 1, 4),
         (3, 2, 3), (3, 3, 5), (4, 2, 5), (4, 3, 3), (4, 4, 4))


def matchings(edges):
    labels = sorted({u for u, v, c in edges})
    for chosen in product(*([i for i, (a, b, c) in enumerate(edges) if a == u]
                            for u in labels)):
        if len({edges[i][1] for i in chosen}) == len(labels):
            yield chosen


def accepted(edges, private):
    for choice in matchings(edges):
        counts = Counter(edges[i][2] for i in choice)
        if all(counts[i] % 2 for i in private):
            yield choice, tuple(sorted((counts - Counter(private)).elements()))


def latin(side, no):
    return tuple((i, j, 4 if (i+j)%3 == 0 else 5 if (i+j)%3 == 2
                  else 2*side if i == 0 else 1+2*(side ^ no))
                 for i, j in product(range(3), repeat=2))


def local_checks():
    assert dict(accepted(LEFT, (4, 5))) == {(0, 9, 2, 7): (1, 3), (4, 5, 6, 7): (0, 3)}
    assert dict(accepted(RELAY, range(2, 6))) == {
        (0, 4, 8, 11, 14): (0,), (1, 3, 7, 10, 14): (1,)}
    assert len(tuple(matchings(LEFT))) == 9
    for side, no in product(range(2), repeat=2):
        tests = dict(accepted(latin(side, no), (4, 5)))
        assert len(tests) == 3
        assert Counter(tests.values()) == {(2*side,): 1, (1+2*(side ^ no),): 2}
    return len(tuple(matchings(RELAY)))


def continuation(stages, no):
    data = list(LEFT)
    ends = [tuple(range(4))]
    n, color = 4, 6
    for _ in range(stages):
        new = []
        for channel, shared in enumerate(ends[-1]):
            names = [shared, color]
            if channel % 2:
                names.reverse()
            new.append(color)
            names.extend(range(color+1, color+5))
            data.extend((n+i, n+j, names[c]) for i, j, c in RELAY)
            n += 5
            color += 5
        ends.append(tuple(new))
    for side in range(2):
        names = (*ends[-1], color, color+1)
        data.extend((n+i, n+j, names[c]) for i, j, c in latin(side, no))
        n += 3
        color += 2
    assert n == color == 10+20*stages
    return tuple(data), ends


def check_linear(edges, marker, default):
    n = len(edges)//3
    assert all(len({(t[i], t[j]) for t in edges}) == len(edges)
               for i, j in combinations(range(3), 2))
    word = sum(1 << e for e in default)
    rows = []
    for shore in range(3):
        part = [[] for _ in range(n)]
        for e, t in enumerate(edges):
            part[t[shore]].append(e+1)
        rows.extend(sorted_row(row, word, marker+1) for row in part)
    assert rows[0][1] == marker+1 and linear(rows)
    split = Split(tuple(rows), by_color=True)
    assert split.program.advances(3) and split.lift(word) == split.program.default
    assert linear(split.program.circuit().clauses)
    return split


def cut_check(edges, ends, no):
    engine = SharedColorTable(edges, 4)
    expected = (1, 0 if no else 2)
    for stage, boundary in enumerate(ends):
        k = 12+60*stage
        a, b = engine.table(range(k)), engine.table(range(k, len(edges)))
        def mask(*channels):
            return sum(1 << engine.names[2, boundary[j]] for j in channels)
        assert a.boundary == b.boundary == mask(0, 1, 2, 3)
        assert a.counts == {(0, mask(1, 3)): 1, (1, mask(0, 3)): 1}
        right = {(0, mask(i, j)): (1+i%2)*(1+j%2)
                 for i in (0, 1+2*no) for j in (2, 3-2*no)}
        assert b.counts == right
        assert tuple(sum(v for (_, w), v in b.counts.items() if w & mask(i))
                     for i in range(4)) == (3, 6, 3, 6)
        assert engine.join(range(k)) == expected
    root = engine.merge(a, b)
    assert root.total() == expected
    default = engine.unrank(root, 0, 0)
    split = check_linear(edges, 4, default)
    words = set()
    for bit, count in enumerate(expected):
        for j in range(count):
            support = engine.unrank(root, bit, j)
            assert len(support) == len(edges)//3 and (4 in support) == bit
            word = sum(1 << e for e in support)
            lifted = split.lift(word)
            assert (lifted >> 3) & 1 == bit and split.decode(lifted) == word
            words.add(word)
    assert len(words) == sum(expected)
    return default, split.program.successor, engine.peak


def affected_distance(edges, changed):
    by_row = {}
    for i, triple in enumerate(edges):
        for row in enumerate(triple):
            by_row.setdefault(row, []).append(i)
    start = 4
    queue = [start]
    distance = {start: 0}
    for i in queue:
        for row in enumerate(edges[i]):
            for j in by_row[row]:
                if j not in distance:
                    distance[j] = 1 + distance[i]
                    queue.append(j)
    assert len(queue) == len(edges)
    return min(distance[i] for i in changed)


def paths(stages):
    cases = []
    for no in range(2):
        data, ends = continuation(stages, no)
        cases.append(cut_check(data, ends, no))
        if stages == 0:
            partial = list(matchings(data))
            assert Counter(4 in row for row in partial) == {0: 216, 1: 108}
            full = {r for r in partial if len({data[i][2] for i in r}) == 10}
            assert Counter(4 in row for row in full) == Counter({0: 1, 1: 2-2*no})
        # The point of the change is the third shore alone.
        if no:
            assert [p[:2] for p in data] == [p[:2] for p in first]
            changed = [i for i, e in enumerate(data) if e != first[i]]
            assert changed == [len(data)-18+j for j in (3, 8, 12, 17)]
            distance = min(affected_distance(e, changed) for e in (first, data))
            assert distance >= stages+1
        first = data
    assert cases[0][0] == cases[1][0]
    changes = sum(a != b for a, b in zip(cases[0][1], cases[1][1], strict=True))
    assert changes == 8
    return stages, len(data), changes, distance, max(c[2] for c in cases)


def rings():
    for count in (2, 3, 4, 5, 6, 12, 33):
        edges = ring(count)
        table = SharedColorTable(edges, 1)
        assert table.join(range(9)) == (2**count, 1)
        if count <= 4:
            allowed = Counter(1 in row for row in matchings(edges)
                              if len({edges[i][2] for i in row}) == 3*count)
            assert allowed == {0: 2**count, 1: 1}


if __name__ == "__main__":
    print("local relay unrestricted", local_checks())
    print("subset visits, survivors, distinct keys", twelves())
    rings()
    for stages in (0, 1, 2, 6, 12):
        print("stages, edges, changed successors, distance, peak width", paths(stages))
