"""Read the reducer's pivot pairs and signed cyclic marks before computing any quotient."""

from collections import Counter
from dataclasses import dataclass

from check_sat_loss_at_five_row_junctions import print_native
from one_marked_row_comparison_at_every_lifted_pivot import exterior_pair


@dataclass(frozen=True)
class PivotRecord:
    pivot: int
    positive_row: int
    negative_row: int


@dataclass(frozen=True)
class NumberedSource:
    rows: tuple
    stars: tuple

    @property
    def sibling_pairs(self):
        return tuple((self.stars[i].pivot, self.stars[i + 1].pivot)
                     for i in range(0, len(self.stars), 2))

    @property
    def marks(self):
        return {star.pivot: (exterior_pair(self.rows[star.positive_row]),
                             exterior_pair(self.rows[star.negative_row]))
                for star in self.stars}


def record_source(rows):
    """Retain primary or fallback numbering directly from the emitted ordinary stream."""
    rows = tuple(tuple(row) for row in rows)
    if not rows or len(rows) % 60:
        raise ValueError("expected an even number of complete thirty-row stars")
    if any(len(row) != 3 or any(type(v) is not int or not v for v in row) for row in rows):
        raise ValueError("expected signed ternary rows with nonzero names")
    first = 1 + max(abs(v) for row in rows for v in row[1:])
    stars = []
    for start in range(0, len(rows), 30):
        j = start // 30
        pivot = first + j
        star = rows[start:start + 30]
        if (any(abs(p) != pivot for p, _, _ in star)
                or len({abs(v) for row in star for v in row[1:]}) != 60):
            raise ValueError("expected the numbered pivot and sixty distinct exterior sites")
        positive = [start + i for i, row in enumerate(star) if row[0] > 0]
        negative = [start + i for i, row in enumerate(star) if row[0] < 0]
        if len(positive) != 15 or len(negative) != 15:
            raise ValueError("expected fifteen rows of each sign")
        left, right = divmod(j % 225, 15)
        stars.append(PivotRecord(pivot, positive[left], negative[right]))
    return NumberedSource(rows, tuple(stars))


def record_from_native(printed):
    """Recover both streams from original native names, allowing row and literal permutations.

    Each once-used helper identifies one source literal. The private address determines
    its clause and literal position. A reprint checks every other row, sign and name.
    """
    printed = tuple(tuple(row) for row in printed)
    if not printed or any(len(row) != 3 or len(set(map(abs, row))) != 3 or 0 in row
                          for row in printed):
        raise ValueError("expected nonempty proper microscopic triples")
    occurrences = Counter(abs(v) for row in printed for v in row)
    helpers = {v for v, count in occurrences.items() if count == 1}
    clause_count, rem = divmod(len(helpers), 3)
    if rem or not clause_count or len(printed) not in (19 * clause_count, 25 * clause_count):
        raise ValueError("the helper and clause counts do not identify a native printer")
    decorated = len(printed) == 25 * clause_count
    step = 4 if decorated else 3
    stride = 3 * step + 1
    anchor = max(occurrences) - stride * clause_count
    literals = [[None] * 3 for _ in range(clause_count)]
    for row in printed:
        private = [v for v in row if abs(v) in helpers]
        if not private:
            continue
        if len(private) != 1 or private[0] <= anchor:
            raise ValueError("malformed numbered helper")
        helper = private[0]
        index, offset = divmod(helper - anchor - 1, stride)
        slot, within = divmod(offset, step)
        raw = [v for v in row if abs(v) < anchor]
        if (index >= clause_count or slot >= 3 or within != 2 or helper - 1 not in row
                or len(raw) != 1 or literals[index][slot] is not None):
            raise ValueError("private address does not encode a single source occurrence")
        literals[index][slot] = raw[0]
    if any(None in row for row in literals):
        raise ValueError("missing numbered source literal")
    source = record_source(literals)
    recovered_anchor, _, blocks = print_native(source.rows, decorated)
    actual = Counter(tuple(sorted(row)) for row in printed)
    expected = Counter(tuple(sorted(row)) for block in blocks for row in block)
    if anchor != recovered_anchor or actual != expected:
        raise ValueError("native clauses disagree with the full numbered reprint")
    return source, decorated
