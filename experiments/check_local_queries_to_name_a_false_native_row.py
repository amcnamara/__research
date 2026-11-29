"""Locate an actual failed five-row printer clause after its raw triple fails."""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import product

from check_sat_loss_at_five_row_junctions import BITS, print_native


def locate(anchor, rows, read, *, decorated, known_anchor=None):
    """Return a zero-based row index in one block. read takes a positive site name."""
    start = read(anchor) if known_anchor is None else known_anchor
    step = 7 if decorated else 5
    # The second literal of the first guarded row is the negative next vertex.
    path = [abs(rows[step*j][1]) for j in range(3)]
    end = read(path[2])
    if end == start:
        pad = read(abs(rows[3*step][2]))
        return 3*step + 2*pad + start
    middle = read(path[1])
    if middle == start:
        return 2*step + start
    first = read(path[0])
    return (step if first == start else 0) + start


def site(word, name):
    return (word >> (name-1)) & 1


def failed(rows, word):
    return {index for index, row in enumerate(rows)
            if not any(site(word, abs(lit)) ^ (lit < 0) for lit in row)}


def core_failures(start, path, pad, step):
    result = set()
    for j, (left, right) in enumerate(zip((start, *path), path)):
        if left != right:
            result.add(j*step+left)
    if path[-1] == start:
        result.add(3*step+2*pad+start)
    return result


# A,B,C indicate an edge leaving the anchor value, D,E a closing row.
# A query node lists its zero branch and then its one branch.
FIRST = ("v1", "B", "A")
CLOSERS = ("pad", "D", "E")
ONE = (FIRST, ("v2", "C", "B"), ("v3", "D", "C"), CLOSERS, ("v1", "E", "A"))
TWO = (
    ("v3", CLOSERS, ("v2", "C", "B")),
    ("v3", CLOSERS, ("v1", "C", "A")),
    ("v3", CLOSERS, FIRST),
    ("v2", ("v3", "D", "C"), FIRST),
    ("v2", ("v3", "E", "C"), FIRST),
)
EXACT = ("v3", CLOSERS, ("v2", "C", FIRST))
MENUS = (tuple("ABCDE"), ONE, TWO, (EXACT,))
ZERO_ERROR = (
    ("v2", ("v3", CLOSERS, "C"), FIRST),
    ("v3", CLOSERS, ("v1", ("v2", "C", "B"), "A")),
)


def follow(tree, values):
    reads = 0
    while isinstance(tree, tuple):
        name, zero, one = tree
        tree = (zero, one)[values[name]]
        reads += 1
    return tree, reads


def randomized_curves(step):
    scores = {known: [None]*(4 if known else 5) for known in (True, False)}
    for start, first, second, end, pad in product(BITS, repeat=5):
        path = first, second, end
        failures = core_failures(start, path, pad, step)
        for known, curve in scores.items():
            for q in range(len(curve)):
                # At zero queries an unobserved anchor is guessed fairly.
                starts = BITS if not known and q == 0 else (start,)
                remaining = q if known else max(0, q-1)
                menu = MENUS[remaining]
                hits = 0
                for orientation in starts:
                    values = dict(v1=first^orientation, v2=second^orientation,
                                  v3=end^orientation, pad=pad)
                    addresses = dict(zip("ABCDE", (orientation, step+orientation,
                                         2*step+orientation, 3*step+orientation, 3*step+2+orientation)))
                    for tree in menu:
                        label, reads = follow(tree, values)
                        assert reads + int(not known and q > 0) <= q
                        hits += addresses[label] in failures
                value = Fraction(hits, len(menu)*len(starts))
                if curve[q] is None or value < curve[q]:
                    curve[q] = value
    for known, curve in scores.items():
        atoms = 5 if known else 10
        assert curve == [min(1, Fraction(1 << q, atoms)) for q in range(len(curve))]
    return scores


def zero_error_costs(step):
    words = list(product(BITS, repeat=5))
    failures = {x: core_failures(x[0], x[1:4], x[4], step) for x in words}
    hard = {(u, u, v, v, 0) for u, v in product(BITS, repeat=2)}
    worst = Fraction(0)
    for start, first, second, end, pad in words:
        values = dict(v1=first^start, v2=second^start, v3=end^start, pad=pad)
        addresses = dict(zip("ABCDE", (start, step+start, 2*step+start,
                                       3*step+start, 3*step+2+start)))
        total = 0
        for tree in ZERO_ERROR:
            label, reads = follow(tree, values)
            assert addresses[label] in failures[start, first, second, end, pad]
            total += reads
        worst = max(worst, Fraction(total, len(ZERO_ERROR)))

    # Unqueried bits use -1. A leaf needs a common failure on all extensions.
    # Only the four hard words carry weight in the expected cost.
    @cache
    def cost(partial):
        extensions = [x for x in words
                      if all(value in (-1, bit) for value, bit in zip(partial, x))]
        weight = sum(x in hard for x in extensions)
        if not weight or set.intersection(*(failures[x] for x in extensions)):
            return 0
        return weight + min(
            sum(cost(partial[:i] + (bit,) + partial[i+1:]) for bit in BITS)
            for i, value in enumerate(partial) if value == -1
        )

    unknown = (-1,) * 5
    anchored = [Fraction(cost((a,) + unknown[1:]), 2) for a in BITS]
    assert anchored == [worst, worst] == [Fraction(5, 2)] * 2
    assert Fraction(cost(unknown), 4) == 1 + worst == Fraction(7, 2)
    return worst, 1 + worst


def simulated_word(raw, anchor, start, path, pad, decorated):
    """Every auxiliary bit here is a constant or the complement of one core bit."""
    values = [start]
    left = start
    for right in path:
        values.extend((right, 1, 0))
        if decorated:
            values.append(1-left)
        left = right
    values.append(pad)
    return raw | sum(v << (anchor+i-1) for i, v in enumerate(values))


def check_mode(decorated):
    step = 7 if decorated else 5
    visits = Counter()
    query_counts = Counter()
    for signs in product(BITS, repeat=3):
        clause = tuple(-i if neg else i for i, neg in enumerate(signs, 1))
        raw = sum(neg << i for i, neg in enumerate(signs))
        anchor, last, blocks = print_native([clause], decorated)
        rows, = blocks
        assert failed([clause], raw) == {0}
        hard_rows = {}
        core_images = set()
        for start in BITS:
            path_names = [abs(rows[step*j][1]) for j in range(3)]
            pad_name = abs(rows[3*step][2])
            for rest in range(1 << (last-anchor)):
                word = raw | (start << (anchor-1)) | (rest << anchor)
                path = tuple(site(word, v) for v in path_names)
                pad = site(word, pad_name)
                failures = failed(rows, word)
                core = core_failures(start, path, pad, step)
                assert core and core <= failures
                for known in (True, False):
                    queried = []
                    def read(v):
                        queried.append(v)
                        return site(word, v)
                    hit = locate(anchor, rows, read, decorated=decorated,
                                 known_anchor=start if known else None)
                    assert hit in core
                    assert len(set(queried)) == len(queried) <= (3 if known else 4)
                    assert all(v in {*path_names, pad_name} or (not known and v == anchor) for v in queried)
                    query_counts[known, len(queried)] += 1
                visits["full words"] += 1
                visits["printed rows scored"] += len(rows)
            for path in product(BITS, repeat=3):
                for pad in BITS:
                    word = simulated_word(raw, anchor, start, path, pad, decorated)
                    assert word.bit_length() <= last
                    assert (site(word, anchor), *(site(word, v) for v in path_names),
                            site(word, pad_name)) == (start, *path, pad)
                    core_images.add(word)
                    core = core_failures(start, path, pad, step)
                    assert failed(rows, word) == core
                    if len(core) == 1:
                        index, = core
                        hard_rows.setdefault((start, index), word)
            assert len({i for s, i in hard_rows if s == start}) == 5
        assert len(core_images) == 32
        assert len({i for _, i in hard_rows}) == 10
        assert len(set(hard_rows.values())) == 10
        visits["injected core words"] += len(core_images)
        visits["singleton failures with distinct addresses"] += len(hard_rows)
    assert {k for known, k in query_counts if known} == {2, 3}
    assert {k for known, k in query_counts if not known} == {3, 4}
    return dict(visits), dict(sorted(query_counts.items()))


if __name__ == "__main__":
    for mode in (False, True):
        print("decorated, exhaustive literal scores, exact query depths",
              mode, *check_mode(mode), flush=True)
        print("Worst success at each hard cap with known and unknown anchor",
              randomized_curves(7 if mode else 5))
        print("Zero-error minimax expected reads with known and unknown anchor",
              zero_error_costs(7 if mode else 5))
