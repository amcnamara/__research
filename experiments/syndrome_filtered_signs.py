"""Finite checks for filtered systematic minors, affine projection, and flat isolation."""
from random import Random

from paired_grassmann_weights import rank


def parity(word):
    return word.bit_count() % 2


def test_filtered_patterns():
    tests = 0
    for size in range(3, 10):
        mask = (1 << size) - 1
        for kind in ("identity", "complement", "weak", "strict"):
            for even in (False, True):
                # Complement on unrestricted messages uses the two contraction pins.
                pairs = []
                outcomes = []
                if kind in ("weak", "strict"):
                    length = size - int(kind == "strict")
                    length -= length % 2
                    pairs = [(2 * i, 2 * i + 1) for i in range(length // 2)]
                elif kind == "complement" and not even:
                    pairs = [(i, size + i) for i in range(2, size)]
                else:
                    pairs = [(i, size + i) for i in range(size - int(even))]
                for x in range(1 << size):
                    if even and parity(x):
                        continue
                    if kind in ("weak", "strict"):
                        is_strict = int(kind == "strict")
                        y = sum(parity(x & ((1 << (i + 1 - is_strict)) - 1)) << i
                                for i in range(size))
                        if x >> length:
                            continue
                        if any(y >> (i + is_strict) & 1 for i in range(1, length, 2)):
                            continue
                    else:
                        y = x ^ (mask if kind == "complement" and parity(x) else 0)
                        if kind == "complement" and not even and ((x | y) & 1):
                            continue
                    word = x | (y << size)
                    assert all(((word >> l) ^ (word >> r)) & 1 == 0 for l, r in pairs)
                    outcomes.append(sum((word >> l & 1) << i for i, (l, _) in enumerate(pairs)))
                assert sorted(outcomes) == list(range(1 << len(pairs))), (size, kind, even)
                tests += 1
    return tests


def test_syndrome_projection():
    rng = Random(2301)
    cases = 0
    for visible, private, sites in ((2, 3, 0), (2, 2, 3), (3, 2, 2), (0, 3, 2)):
        total = visible + private
        for _ in range(32):
            eq = [(rng.randrange(1 << total), rng.randrange(2)) for _ in range(2)]
            rows = [rng.randrange(1 << total) for _ in range(sites)]
            truth = rng.randrange(1 << (1 << sites))
            syndrome = lambda x: sum(parity(x & r) << i for i, r in enumerate(rows))
            points = [x for x in range(1 << total) if all(parity(x & r) == b for r, b in eq)]
            vertical = {syndrome(z << visible) for z in range(1 << private)
                        if all(not parity((z << visible) & r) for r, _ in eq)}
            for x in range(1 << visible):
                lifts = [w for w in points if w % (1 << visible) == x]
                if not lifts:
                    continue
                section = syndrome(lifts[0])
                assert {syndrome(w) for w in lifts} == {section ^ k for k in vertical}
                assert any(truth >> syndrome(w) & 1 for w in lifts) == any(
                    truth >> (section ^ k) & 1 for k in vertical)
            cases += 1
    return cases


def test_isolation():
    # Pin a Bell subspace inside a larger union. It has arbitrary linear appendices,
    # hence an injective lift. Each rival is an entire independently marked hyperplane.
    # Duplicate colors are planted so that the small example retains two Bell pairs.
    rng = Random(29307)
    counts = 0
    for _ in range(14):
        bell, deleted = 4, 2
        site_count = 2 * bell + deleted
        tags = []
        for k in range(2):  # left and right endpoint copies
            a, b = rng.randrange(4), rng.randrange(4)
            tags.extend([a, a, b, b])
        marks = tags + [rng.randrange(4), rng.randrange(4)]
        appendices = [rng.choice([0, 3, 12, 15]) for _ in range(deleted)]
        target = {x | (x << bell) |
                  (sum(parity(x & a) << i for i, a in enumerate(appendices)) << (2 * bell))
                  for x in range(1 << bell)}
        def signature(w):
            res = 0
            for i, mark in enumerate(marks):
                if w >> i & 1:
                    res ^= mark
            return res
        assert all(not signature(w) for w in target if ((w ^ (w >> 1)) & 5) == 0)
        obtained = []
        for w in range(1 << site_count):
            if w not in target and not signature(w):
                continue
            left, right = w & 15, (w >> 4) & 15
            if any((v ^ (v >> 1)) & 5 for v in (left, right)):
                continue
            if any(sum(w >> i & 1 for i in range(2 * bell, site_count)
                       if marks[i] == group) % 2 for group in (1, 2, 3)):
                continue
            assert w in target and not signature(w)
            obtained.append((left & 1) | ((left & 4) >> 1) |
                            ((right & 1) << 2) | ((right & 4) << 1))
        assert sorted(obtained) == [0, 5, 10, 15]
        counts += 1
    for j in range(1, 8):
        ones = (1 << j) - 1
        for word in range(1 << j):
            cols = [(1 << i) ^ (ones if word >> i & 1 else 0) for i in range(j)]
            assert (rank(cols) == j) == (not parity(word))
            counts += 1
    return counts


if __name__ == "__main__":
    print("Systematic homogeneous patterns at both parity filters:", test_filtered_patterns())
    print("Existential projected carrier and syndrome fibers:", test_syndrome_projection())
    print("Unrelated-flat isolation and parity determinant checks:", test_isolation())
