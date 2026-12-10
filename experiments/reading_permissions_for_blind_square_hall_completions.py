"""Ordered square-host completions from local reports, and a regular hidden-permutation input family."""

from itertools import pairwise

from blind_hall_coverage_on_a_fixed_square_support import (
    named_word, permutations_for_blocks,
)


# The six equations have unique true variables 0 and 5. Each variable occurs three times.
GADGET = ((0, 1, 2), (0, 1, 3), (0, 2, 4), (1, 4, 5), (2, 3, 5), (3, 4, 5))
PORTS = (0, 1, 5)


def selector(reports):
    """Choose one matching and its complete named Hall clique from the true position in each row."""
    if not reports or any(v not in (0, 1, 2) for v in reports):
        raise ValueError("expected one of the three true positions per old triple")
    opts = permutations_for_blocks(len(reports))
    guess, slots = 0, set()
    for i, r in enumerate(reports):
        local = (r == 1, r == 1, r == 2, r == 2)
        for b, flip in enumerate(local):
            guess |= opts[4*i+b][flip]
        x, y, z = (r == p for p in range(3))
        bits = (x, y, x+y, 0, x+y, z, 1, 0)
        slots.update(8*i+j for j, v in enumerate(bits) if v)
    return guess, named_word(8*len(reports)+1, slots)


def report_from_matching(bits):
    """Return the input-independent local report, or None for an impossible square choice."""
    p, q, a, b = bits
    if a != b:
        return None
    if a:
        return 2
    return p if p == q else None


def hidden_clauses(permutation, labels):
    k = len(permutation)
    if (k < 1 or sorted(permutation) != list(range(k)) or len(labels) != k or
            any(s not in (0, 1, 2) for s in labels)):
        raise ValueError("expected a permutation and one trit per payload row")
    anchors = [tuple(6*j + v for v in row) for j in range(k) for row in GADGET[1:]]
    payload = [tuple(6*j + ((p-s) % 3) for p in range(3))
               for j, s in zip(permutation, labels, strict=True)]
    return tuple(anchors + payload)


class HiddenPermissionProjection:
    """Project each actual missing cell to a constant or a single tagged permutation entry."""

    def __init__(self, k):
        if k < 1:
            raise ValueError("expected at least one regular block")
        self.k = k
        self.n = 48*k + 1
        self.first = {}
        self.last = {}
        for j in range(k):
            for u in range(3):
                occurrences = [8*(5*j+r) + PORTS[row.index(u)]
                               for r, row in enumerate(GADGET[1:]) if u in row]
                self.first[occurrences[0]] = j, u
                self.last[occurrences[-1]] = j, u
        self.true_senders = tuple(v for v, (_, u) in self.last.items() if u == 0)
        self.payload = {8*(5*k+i) + port: (i, pos) for i in range(k)
                        for pos, port in enumerate(PORTS)}
        self.fixed = set()
        terminal = self.n-1
        for row in range(6*k):
            a = 8*row
            self.fixed.update([(a+2, a+4), (a+4, a+2), (terminal, a+6),
                               (a+3, terminal), (a+7, terminal)])
        for j in range(k):
            for v in range(6):
                occurrences = [8*(5*j+r) + PORTS[row.index(v)]
                               for r, row in enumerate(GADGET[1:]) if v in row]
                if v not in GADGET[0]:
                    occurrences.append(occurrences[0])
                self.fixed.update(pairwise(occurrences))

    def entry(self, u, v):
        if not (0 <= u < self.n and 0 <= v < self.n):
            raise ValueError("missing-matrix coordinate outside the board")
        if u in self.last and v in self.payload:
            j, variable = self.last[u]
            i, position = self.payload[v]
        elif u in self.payload and v in self.first:
            i, position = self.payload[u]
            j, variable = self.first[v]
        else:
            return int((u == v and u < self.n-1) or (u, v) in self.fixed)
        return i, j, (position-variable) % 3

    def recover(self, positive):
        """Use positive permission reads only; success supplies the full saturation and original indices."""
        reports = []
        for i in range(self.k):
            for name in self.true_senders:
                for p, port in enumerate(PORTS):
                    if not positive(name, 8*(5*self.k+i)+port):
                        reports.append(p)
                        break
                else:
                    continue
                break
            else:
                raise ValueError("the payload has no incoming true occurrence")
        known = [next(p for p, u in enumerate(row) if u in (0, 5)) for row in GADGET[1:]]
        return selector(tuple(known*self.k + reports)), tuple(reports)


def bit_projection(value, permutation, labels):
    if isinstance(value, int):
        return value
    i, j, s = value
    return int(permutation[i] == j and labels[i] == s)


def tripled(clauses):
    return tuple(row[h:]+row[:h] for row in clauses for h in range(3))


def rotated_entry(projection, u, v):
    """Project the equal-multiplicity tripling of a source without singleton occurrences."""
    side = 3*(projection.n-1)+1
    if not (0 <= u < side and 0 <= v < side):
        raise ValueError("cell outside the tripled board")
    terminal = side-1
    if u == v:
        return int(u != terminal)
    if u == terminal:
        return int(v % 8 == 6)
    if v == terminal:
        return int(u % 8 in (3, 7))
    row, a = divmod(u, 8)
    col, b = divmod(v, 8)
    if a not in PORTS or b not in PORTS:
        return int(row == col and (a, b) in ((2, 4), (4, 2)))
    ru, hu = divmod(row, 3)
    rv, hv = divmod(col, 3)
    old_u = 8*ru + PORTS[(PORTS.index(a)+hu) % 3]
    old_v = 8*rv + PORTS[(PORTS.index(b)+hv) % 3]
    if old_u == old_v:
        return int(hv == hu+1)
    return projection.entry(old_u, old_v) if hu == 2 and hv == 0 else 0
