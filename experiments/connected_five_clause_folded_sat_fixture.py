"""A finite slice of true positive-noise chart rows on connected five-occurrence inputs."""

from collections import Counter, defaultdict
from itertools import product
from random import Random

from high_girth_tables_for_balanced_pivot_sources import ordinary_rows


def old_chain(cores):
    if type(cores) is not int or cores < 2:
        raise ValueError("expected at least two old triples")
    rows = [[[3*i + j + 1 for j in range(3)] for _ in range(5)] for i in range(cores)]
    for i in range(cores - 1):
        rows[i][0][2], rows[i+1][1][2] = rows[i+1][1][2], rows[i][0][2]
    return tuple(tuple(-v if corner & (1 << j) else v for j, v in enumerate(row))
                 for group in rows for corner, row in enumerate(group))


def path_charts(cores, *, old_source=None):
    template = old_chain(cores)
    rows = template if old_source is None else tuple(tuple(row) for row in old_source)
    if (len(rows) != len(template) or
            any(type(v) is not int for row in rows for v in row) or
            any(tuple(map(abs, a)) != tuple(map(abs, b)) for a, b in zip(rows, template))):
        raise ValueError("expected the exchanged five-occurrence path supports in producer order")
    return tuple(rows[5*i + (0 if outgoing else 2)]
                 for i in range(cores) for outgoing in range(1 + (i < cores-1)))


def projection(first, frozen, variable):
    """List the two selected left bits at every satisfying assignment of the right chart."""
    def allowed(row):
        return [dict(zip(map(abs, row), bits)) for bits in product((0, 1), repeat=3)
                if any(b != int(lit < 0) for lit, b in zip(row, bits))]
    return tuple(y[abs(frozen[0])] + 2*x[variable]
                 for x, y in product(allowed(first), allowed(frozen)))


def check_pair(proj, false_mask, first, second, sign_first, sign_second):
    """Check the exact forced difference and count optional flips at positive noise."""
    optional = flips = 0
    differences = set()
    for cell in proj:
        raw = ((first ^ second) >> cell) & 1
        difference = raw ^ sign_first ^ sign_second
        differences.add(raw)
        if (false_mask >> cell) & 1:
            assert difference == 1
        else:
            optional += 1
            flips += difference
    assert differences == {0, 1}
    return flips, optional


def path_frames(charts, frozen, heavy, opposed):
    """Choose the retained pairs on each actual two-copy chart before naming them."""
    if type(heavy) is not int or heavy < 1:
        raise ValueError("expected positive packet multiplicity")
    proto = []
    for i, (left, right) in enumerate(zip(charts, charts[1:])):
        common = min(set(map(abs, left)).intersection(map(abs, right)))
        for row, false, sign in ((left, 5, 1), (right, 10, 0)):
            proj = projection(row, frozen, common)
            assert len(proj) == 49 and check_pair(proj, false, 0, 10, 0, sign)[0] == 0
        frame = []
        for node, neg_second in ((i, True), (i+1, False)):
            for j in range(15):
                index = 30*(node % 2) + 2*j
                frame.extend((((node, 0, index), 1), ((node, 10, index+1), -1 if neg_second else 1)))
        proto.append((frame, heavy if i % 2 == 0 else 1))
    if opposed:
        # The four translated-name pairings use the same special copied names.
        # Other bank rows use the first pairing, as in the original opposite-sign fixture.
        proj = projection(charts[0], frozen, abs(charts[0][0]))
        pairs = [((0, 2, 0, 1), (4, 10, 0, 0)), ((0, 4, 0, 1), (2, 10, 0, 1))]
        reserved = {0: 0, 10: 1, 2: 2, 4: 3}
        for positive, negative in pairs:
            frame = []
            spare = iter(range(4, 60))
            for j in range(30):
                a, b, sa, sb = (positive if j == 0 else negative if j == 15 else pairs[0][j >= 15])
                check_pair(proj, 9 if j < 15 else 6, a, b, sa, sb)
                for table, sign in ((a, sa), (b, sb)):
                    index = reserved[table] if j in (0, 15) else next(spare)
                    frame.append(((0, table, index), -1 if sign else 1))
            proto.append((frame, 1))
    return proto


def encode_frames(proto, seed):
    """Give each copied table a blinded physical name, then append whole-star complements."""
    proto = tuple(proto)
    keys = sorted({key for frame, _ in proto for key, _ in frame})
    codes = list(range(1, len(keys) + 1))
    if seed is not None:
        rng = Random(seed)
        rng.shuffle(codes)
        codes = [x if rng.randrange(2) else -x for x in codes]
    names = dict(zip(keys, codes))
    result = []
    for raw, weight in proto:
        assert len({key[2] for key, _ in raw}) == 60
        signed = tuple(names[key]*s for key, s in raw)
        result.extend(((signed, weight), (tuple(-v for v in signed), weight)))
    return tuple(result)


def path_inventory(cores, heavy=4096, *, seed=None, opposed=True, old_source=None):
    """Return (signed sixty-end frame, repetition count) in compiler order.

    The alternating weights and retained frame menu are finite test choices.
    A seed hides the exterior names and their individual sign frames.
    """
    charts = path_charts(cores, old_source=old_source)
    frozen = tuple((1 if x > 0 else -1)*(3*cores + abs(x)) for x in charts[0])
    return encode_frames(path_frames(charts, frozen, heavy, opposed), seed)


def marked_counts(inventory, copies):
    """Count every actual cyclic address, including the incomplete final period of each frame."""
    counts = defaultdict(Counter)
    offset = 0
    for frame, times in inventory:
        length = times*copies
        for address in range(225):
            weight = (length + 224 - (address-offset) % 225) // 225
            if weight:
                left, right = divmod(address, 15)
                terms = (*frame[2*left:2*left+2], *frame[30+2*right:32+2*right])
                target = 1 ^ (sum(v < 0 for v in terms) % 2)
                counts[tuple(sorted(map(abs, terms)))][target] += weight
        offset += length
    assert sum(w.total() for w in counts.values()) == offset
    return counts


def numbered_rows(inventory, copies):
    """Literal numbered ternaries with a singleton clone for each copied right name."""
    return ordinary_rows(tuple((j, frame) for j, (frame, times) in enumerate(inventory)
                               for _ in range(copies*times)))
