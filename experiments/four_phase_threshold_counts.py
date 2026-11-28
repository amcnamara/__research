"""Exact sector counts for the three triangle laps by threshold inclusion-exclusion."""

from itertools import combinations, product
from math import comb, prod


def _pins(mapping, length, alphabet):
    values = dict(mapping) if mapping is not None else {}
    if any(i not in range(length) or a not in range(alphabet) for i, a in values.items()):
        raise ValueError("pin outside its site range or alphabet")
    return values


def _private_matrices(law, b, mode):
    """Integer transfer from the previous private bit to the current one."""
    matrices = []
    shift = 2 * law.penalty + 1
    previous = law.previous(b, mode == "closed")
    for i in range(law.length):
        start = i % law.n
        present = mode != "open" or start != 0
        helper = mode != "open" or start > 1
        source = i + law.n - 1 if mode == "closed" and start == 0 else i-1
        corner = law.helper_corners[source]
        current_b = (b >> i) & 1
        wall = current_b == ((previous >> i) & 1)
        table = []
        for left, right in product(range(2), repeat=2):
            half_units = 1 if wall else 2 * int(right == current_b)
            charge = (law.penalty // 2) * half_units if present else 0
            if helper and (left, right) == corner:
                value = ((1 << law.penalty) + 1) << (shift - charge - law.penalty - 1)
            else:
                value = 1 << (shift - charge)
            table.append(value)
        matrices.append(table)
    return matrices


def _trace(matrices, start, stop, fixed, ones):
    a, b, c, d = 1, 0, 0, 1
    for i in range(start, stop):
        e, f, g, h = matrices[i]
        if (fixed >> i) & 1:
            if (ones >> i) & 1:
                e = g = 0
            else:
                f = h = 0
        a, b, c, d = a*e + b*g, a*f + b*h, c*e + d*g, c*f + d*h
    return a + d


def phase_counts(law, mode="printed", records=None, private=None):
    """Masses of the four start-masked majorities and their remainder in integer_scale units."""
    if mode not in ("open", "closed", "printed"):
        raise ValueError("expected open, closed or printed")
    records = _pins(records, law.n, 4)
    private = _pins(private, law.length, 2)
    pinned = sum(1 << i for i in private)
    ones = sum(a << i for i, a in private.items())
    block = law.length if mode == "printed" else law.n
    starts = range(0, law.length, block)
    nonstart_masks = [sum(1 << i for i in positions) & ~law.starts
                      for positions in law.positions]
    threshold = law.n // 2 + 1
    coefficients = {j: (-1)**(j-threshold) * comb(j-1, threshold-1)
                    for j in range(threshold, law.n+1)}
    mass = dict.fromkeys(range(4), 0)
    total = 0
    choices = [(records[v],) if v in records else range(4) for v in range(law.n)]
    for word in product(*choices):
        b = law.alternating ^ sum(law.full_labels[v][8*p][0] for v, p in enumerate(word))
        matrices = _private_matrices(law, b, mode)

        def count(extra):
            return prod(_trace(matrices, i, i+block, pinned | extra, ones | (~b & extra))
                        for i in starts)

        total += count(0)
        for p in range(4):
            eligible = [mask for q, mask in zip(word, nonstart_masks)
                        if p == q and not (pinned & mask & ~(ones ^ b))]
            for j in range(threshold, len(eligible)+1):
                # Masks of different triangle names have disjoint supports.
                mass[p] += coefficients[j] * sum(count(sum(group))
                                                 for group in combinations(eligible, j))
    mass[None] = total - sum(mass.values())
    return mass


def sample_sector(law, sector, rng, mode="printed", records=None, private=None):
    """Use one uniform integer rank to draw the retained pair conditional on a sector."""
    records = _pins(records, law.n, 4)
    private = _pins(private, law.length, 2)
    masses = phase_counts(law, mode, records, private)
    if sector not in masses or not masses[sector]:
        raise ValueError("unknown sector or zero mass under the supplied pins")
    rank = rng.randrange(masses[sector])
    for pins, length, arity in ((records, law.n, 4), (private, law.length, 2)):
        for i in range(length):
            if i in pins:
                continue
            for a in range(arity-1):
                pins[i] = a
                weight = phase_counts(law, mode, records, private)[sector]
                if rank < weight:
                    break
                rank -= weight
            else:
                pins[i] = arity-1
    b = law.alternating ^ sum(law.full_labels[i][8*a][0] for i, a in records.items())
    h = sum(a << i for i, a in private.items())
    return b, h
