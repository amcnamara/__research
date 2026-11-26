"""Exhaust the cut lemma for recurrent K4 cycle-space blocks, using only binary arithmetic."""
from collections import Counter
from itertools import product


def parity(word):
    return word.bit_count() % 2


# A cycle word has systematic part w and three further coordinates Fw.
PAIR_MASKS = (0b011, 0b101, 0b110)
EXTRA = tuple(sum(parity(w & edge) << i for i, edge in enumerate(PAIR_MASKS)) for w in range(8))
SUPPORTED = {
    (v, e): [w for w in range(1, 8) if not (w & ~v or EXTRA[w] & ~e)]
    for v in range(8) for e in range(8)
}


def inconsistent(equations):
    """Bit zero is the constant on the right. A row equal to one is a contradiction."""
    pivots = {}
    for residual in equations:
        while residual > 1:
            lead = residual.bit_length() - 1
            if lead not in pivots:
                pivots[lead] = residual
                break
            residual ^= pivots[lead]
        if residual == 1:
            return True
    return False


def check_cut(cut):
    # U contains the nonzero states reachable from zero. Every listed transition
    # would leave U, or reach a new nonzero state immediately from zero.
    inside = {i for i in range(1, 8) if cut & (1 << (i - 1))}
    forbidden = [
        (v | (s << 3), v) for s in {0} | inside for v in range(1, 8)
        if (s ^ v) not in inside
    ]
    # At v equal to a unit vector the sole possible nonzero supported w is v.
    # Its F-coordinates give separate necessary constraints on each linear row.
    row_options = [
        [
            row for row in range(64)
            if all(parity(row & argument) for argument, v in forbidden
                   if v.bit_count() == 1 and edge & v)
        ]
        for edge in PAIR_MASKS
    ]
    counts = Counter()
    for extra_rows in product(*row_options):
        equations = []
        for argument, v in forbidden:
            e = sum(parity(row & argument) << i for i, row in enumerate(extra_rows))
            candidates = SUPPORTED[v, e]
            if not candidates:
                counts["missing supported cycle"] += 1
                break
            if len(candidates) == 1:
                # Three affine linear forms on six inputs have 21 unknown bits.
                w = candidates[0]
                affine_argument = argument | 64
                coefficients = sum(affine_argument << (7*i) for i in range(3) if w & (1 << i))
                equations.append((coefficients << 1) | 1)
        else:
            if not inconsistent(equations):
                raise AssertionError(f"unresolved cut {cut}, extra rows {extra_rows}")
            counts["inconsistent forced parities"] += 1
    return counts


if __name__ == "__main__":
    totals = Counter()
    for cut in range(128):
        totals.update(check_cut(cut))
    print("All 128 cuts of the seven nonzero states excluded.")
    for cause, count in sorted(totals.items()):
        print(f"{count} maps eliminated by {cause}")
