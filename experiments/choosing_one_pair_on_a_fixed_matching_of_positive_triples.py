"""Restrict the live prohibition problem to one positive matching at each size.

Only H and the chronological ban list need reach the predictor. All positions
in decoded positive clauses are one based. Bans use the original caller's
zero-based coordinates, in increasing order. A refusal is inconclusive.
"""

from collections import defaultdict
from dataclasses import dataclass
from itertools import combinations, pairwise, product
from math import isqrt

from keeping_one_solution_by_deleting_a_single_pair_pattern import (
    clause,
    list_up_to,
    pairs,
)


def holds(word, rows):
    return all(any(word[abs(a) - 1] == (a > 0) for a in row) for row in rows)


def matching(H):
    assert H % 3 == 0
    return [(i + 1, i + 2, i + 3) for i in range(0, H, 3)]


def avoid(a, b):
    """Disallow simultaneous truth of signed literals a and b."""
    assert abs(a) != abs(b)
    if abs(a) > abs(b):
        a, b = b, a
    return abs(a) - 1, abs(b) - 1, int(a > 0), int(b > 0)


def rounds(n, A, bank):
    """Find a short, nonempty projection, even at a single name or a nonfull pair."""
    members = {}
    for i in range(1, n + 1):
        seen = []
        for a in (-i, i):
            W = list_up_to(n, A, bank, [a])
            if 0 < len(W) < bank:
                return ((-a, -a), W), None
            if W:
                seen.append(a > 0)
        if not seen:
            return None, None
        members[i] = seen
    tables = {}
    for i, j in combinations(members, 2):
        table = set()
        for a, b in product(members[i], members[j]):
            x, y = i if a else -i, j if b else -j
            W = list_up_to(n, A, bank, [x, y])
            if 0 < len(W) < bank:
                return ((-x, -y), W), None
            if W:
                table.add((int(a), int(b)))
        tables[i, j] = table
    return None, (members, tables)


def shrink(members, tables):
    """Omit fixed names, identify equal and complementary literals, then
    add only those missing settings that still need an edge."""
    fixed = {}
    reps = []
    lit = {}
    for i, seen in members.items():
        if len(seen) == 1:
            fixed[i] = int(seen[0])
        else:
            for j in reps:
                T = tables[j, i]
                if len(T) == 2:
                    lit[i] = lit[j] if (1, 1) in T else -lit[j]
                    break
            else:
                reps.append(i)
                lit[i] = len(reps)
    bars = []
    A = []
    for i, j in combinations(reps, 2):
        T = tables[i, j]
        assert len(T) >= 3
        if len(T) == 3:
            u, v = next(iter(set(pairs) - T))
            a, b = lit[i] * (2 * u - 1), lit[j] * (2 * v - 1)
            if list_up_to(len(reps), A, 1, [a, b]):
                bars.append((a, b))
                A.append((-a, -b))
    return fixed, lit, reps, bars


def dimensions(n, m, bank, width):
    """A common input-independent length. For schedules depending on H
    take any larger twice-square multiple of three satisfying this bound."""
    # Paths use 3m occurrence slots, two ends per class and at most
    # width-1 further slots per class with a fresh positive triple each.
    # Reserve log(bank)+2 extra positions for every possible class pair.
    k = (bank - 1).bit_length() + 2
    total = 3 * (m + n * (1 + max(0, width - 1))) + k * n * (n - 1) // 2
    return 18 * (isqrt((max(1, total) - 1) // 18) + 1) ** 2


@dataclass
class Call:
    H: int
    history: list
    owner: dict
    reps: list
    pos: dict
    fixed: dict
    guards: dict
    links: list
    joins: list
    raw: dict

    def push(self, source):
        """Lift a full satisfying word of the logical binary history."""
        y = [self.guards.get(i) for i in range(1, self.H + 1)]
        for i, a in self.owner.items():
            y[i - 1] = source[self.reps[abs(a) - 1] - 1] ^ int(a < 0)
        assert None not in y
        return tuple(y)

    def pull(self, move):
        """A move on two arbitrary copies translates to a move on two representatives."""
        i, j, u, v = move
        a, b = self.owner[i + 1], self.owner[j + 1]
        return avoid(
            self.reps[abs(a) - 1] * (2 * u - 1) * (1 if a > 0 else -1),
            self.reps[abs(b) - 1] * (2 * v - 1) * (1 if b > 0 else -1),
        )

    def unpack(self, y):
        """Signed path starts recover the logical assignment after closure."""
        val = {a: y[abs(P[0]) - 1] ^ int(P[0] < 0) for a, P in self.pos.items()}
        out = self.fixed.copy()
        for i, a in self.raw.items():
            out[i] = val[abs(a)] ^ int(a < 0)
        return tuple(out[i + 1] for i in range(len(out)))


def encode(n, F, profile, bank=1, width=0, H=None):
    fixed, lit, reps, bars = shrink(*profile)
    assert len(reps) >= 2 and any(len(t) == 4 for t in profile[1].values())
    low = dimensions(n, len(F), bank, width)
    H = low if H is None else H
    assert H >= low and H % 18 == 0 and isqrt(H // 2) ** 2 == H // 2
    rows = iter(matching(H))
    sites = defaultdict(list)
    guards = {}
    for row, letters in zip(F, rows):
        assert len(row) == 3
        for a, i in zip(row, letters, strict=True):
            if abs(a) in fixed:
                guards[i] = fixed[abs(a)] ^ int(a < 0)
            else:
                t = lit[abs(a)] * (1 if a > 0 else -1)
                sites[abs(t)].append(i if t > 0 else -i)
    pos = {}
    owner = {}
    links = []
    for a in range(1, len(reps) + 1):
        lo, hi, f = next(rows)
        guards[f] = 0
        P = [lo, *sites[a]]
        while len(P) < width:
            i, j, k = next(rows)
            guards[j] = guards[k] = 1
            P.append(i)
        P.append(-hi)
        pos[a] = P
        owner.update({abs(x): a if x > 0 else -a for x in P})
        links.extend((x, -y) for x, y in pairwise(P))
    vacant = []
    for row in rows:
        guards.update(dict.fromkeys(row, 1))
        vacant.extend(row)

    def extreme(a):
        return pos[a][-1] if a > 0 else -pos[-a][0]

    joins = [(extreme(a), extreme(b)) for a, b in bars]
    # Each spare position d can deviate from its final value only if a
    # future pair occurs. Give each interpath join its own free positions.
    trigger = {}
    for join in joins:
        for _ in range((bank - 1).bit_length() + 2):
            trigger[vacant.pop()] = join
    history = []
    for i, c in sorted(guards.items()):
        a, b = trigger.get(i, links[0])
        d = -i if c else i
        history.extend((avoid(d, -a), avoid(d, -b)))
    history.extend(avoid(*p) for p in links + joins)
    assert len(owner) + len(guards) == H
    return Call(H, history, owner, reps, pos, fixed, guards, links, joins, lit)


def search(n, F, rule, *, bank=1, width=0, H=None, log=None):
    """Use rule(H, history) only at the fixed disjoint positive input.
    Clock the supplied rule independently. An invalid response stops the test."""
    assert n >= 0 and bank >= 1 and width >= 0
    assert all(len(row) == 3 and all(1 <= abs(x) <= n for x in row) for row in F)
    A = []
    if log is None:
        log = []
    for _ in range(1 + 2 * n + 2 * n * (n - 1)):
        short, profile = rounds(n, A, bank)
        if short:
            row, W = short
            for x in W:
                if holds(x, F):
                    log.append(("hit", row))
                    return x
            A.append(row)
            log.append(("short", row))
            continue
        if not profile:
            log.append(("empty",))
            return
        _, tables = profile
        if not any(len(t) == 4 for t in tables.values()):
            W = list_up_to(n, A, n + 2)
            assert len(W) <= n + 1
            log.append(("end", len(W)))
            return next((x for x in W if holds(x, F)), None)
        R = encode(n, F, profile, bank, width, H)
        move = rule(R.H, tuple(R.history))
        if (
            type(move) is not tuple
            or len(move) != 4
            or any(type(x) is not int for x in move)
            or move[2:] not in pairs
            or not 0 <= move[0] < move[1] < R.H
            or any(i + 1 not in R.owner for i in move[:2])
            or abs(R.owner[move[0] + 1]) == abs(R.owner[move[1] + 1])
        ):
            return
        cut = R.pull(move)
        i, j, _, _ = cut
        if len(tables[i + 1, j + 1]) != 4:
            return
        A.append(clause(*cut))
        log.append(("ask", len(R.reps), move, cut, len(R.history)))
    raise AssertionError("no projection was lost")
