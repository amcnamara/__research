"""A single deterministic sequence of full-pair calls with no history rebuild.

The varying data in the starting history are two signs per slot. Rule
receives only (H,J) at a ready step of the original caller.
"""

from dataclasses import dataclass
from itertools import combinations, pairwise, product
from math import isqrt

from choosing_a_pair_without_finding_a_propagation_witness import (
    affine_rows,
    pivots,
    reduce_bit,
)
from choosing_one_pair_on_a_fixed_matching_of_positive_triples import (
    avoid,
    clause,
    holds,
    matching,
    pairs,
)
from keeping_one_solution_by_deleting_a_single_pair_pattern import core
from reading_a_forced_pattern_from_the_history_alone import absent, close


def template(n):
    """All proper signed triples. The two single-bit clauses are a separate small control."""
    if n == 1:
        return [(1, 1, 1), (-1, -1, -1)]
    if n < 3:
        raise ValueError("pad width one or two with fresh variables")
    return [
        tuple(i * s for i, s in zip(e, t, strict=True))
        for e in combinations(range(1, n + 1), 3)
        for t in product((-1, 1), repeat=3)
    ]


@dataclass
class Setup:
    H: int
    n: int
    J: tuple
    paths: dict
    fixed: dict
    switched: tuple

    def inject(self, x):
        v = self.fixed.copy()
        for i, P in self.paths.items():
            for a in P:
                v[abs(a)] = x[i - 1] ^ int(a < 0)
        return tuple(v[i] for i in range(1, self.H + 1))

    def extract(self, y):
        return tuple(y[self.paths[i][0] - 1] for i in range(1, self.n + 1))


def start(n, active, *, width=0, bank=1, catalog=None, size_hint=0):
    """The choice of catalog, H, links and order is independent of active."""
    slots = template(n) if catalog is None else list(catalog)
    assert bank >= 1 and width >= 0
    assert set(active) <= set(slots) and len(slots) == len(set(slots))
    # One hinge p per slot. Disabled when the first p changes sign.
    # At the median the two link polarities change, conserving the counts.
    N = n + len(slots)
    assert N >= 2 and bank <= 2 ** (N - 2)
    P = {a: [] for a in range(1, N + 1)}
    fixed = {}
    nextsite = 1
    markers = []
    for i, row in enumerate(slots):
        a, b, c = row
        assert len(row) == 3 and all(1 <= abs(k) <= n for k in row)
        v = n + 1 + i
        markers.append(nextsite + 2)
        for x in (a, b, v if row in active else -v, a, c, -v):
            P[abs(x)].append(nextsite if x > 0 else -nextsite)
            nextsite += 1
    # Unswitched dummy occurrence before each control makes its length odd.
    for i in range(n + 1, N + 1):
        P[i].insert(0, nextsite)
        fixed.update({nextsite + 1: 1, nextsite + 2: 1})
        nextsite += 3
    # Small n: add enough active positions to expose prescribed fixed
    # budgets. All inserted sites use automatically true matching rows.
    need = max(0, width + 1, (bank - 1).bit_length() + 4)
    for i, p in P.items():
        while len(p) + 2 < need:
            p.insert(0, nextsite)
            fixed.update({nextsite + 1: 1, nextsite + 2: 1})
            p.append(nextsite + 3)
            fixed.update({nextsite + 4: 1, nextsite + 5: 1})
            nextsite += 6
        p.insert(0, nextsite)
        p.append(-nextsite - 1)
        fixed[nextsite + 2] = 0
        nextsite += 3
    h = sum(map(len, P.values()))
    # Enough room even if every possible full edge gets its own turn.
    E = (h * h - sum(len(p) ** 2 for p in P.values())) // 2
    size = max(size_hint, nextsite - 1, 2 * (E - h - N) + 1)
    H = 18 * (isqrt((size - 1) // 18) + 1) ** 2
    fixed.update(dict.fromkeys(range(nextsite, H + 1), 1))
    first, second = P[1][:2]
    J = []
    for i, x in fixed.items():
        dev = -i if x else i
        J.extend((avoid(dev, -first), avoid(dev, second)))
    for p in P.values():
        J.extend(avoid(a, -b) for a, b in pairwise(p))
    assert len(fixed) + h == H and 2 * (len(J) + E) < 5 * H
    assert [abs(P[i][len(P[i]) // 2]) for i in range(n + 1, N + 1)] == markers
    return Setup(H, n, tuple(J), P, fixed, tuple(markers))


def patterns(R, cap, lit=0):
    """Enumerate up to cap binary completions. R is the full implication closure.
    For a consistent partial assignment, any still unset bit can branch both ways."""
    n = len(R) // 2
    even = (4**n - 1) // 3
    stack = [lit]
    out = []
    while stack and len(out) < cap:
        mask = stack.pop()
        if mask & (mask >> 1) & even:
            continue
        W = even & ~(mask | (mask >> 1))
        if not W:
            out.append(tuple((mask >> (2 * i + 1)) & 1 for i in range(n)))
        else:
            p = (W & -W).bit_length() - 1
            stack.extend((mask | R[p + 1], mask | R[p]))
    return out


def state(S, J, width, bank):
    """Keep the actual names. Only the guards forced even before any
    reply are stripped internally. No choices on this suffix are altered."""
    U = sorted(abs(i) - 1 for P in S.paths.values() for i in P)
    rank = {i: j for j, i in enumerate(U)}
    A = [clause(rank[i], rank[j], a, b) for i, j, a, b in J[2 * len(S.fixed) :]]
    m = len(U)
    R = close(m, A)
    if R is None:
        return [], [], None
    E = []
    small = None
    for i, j in combinations(range(m), 2):
        if not any(absent(R, i, j, a, b) for a, b in pairs):
            E.append((i, j))
            if bank == 1 or small:
                continue
            for a, b in pairs:
                B = patterns(R, bank, R[2 * i + a] | R[2 * j + b])
                if len(B) < bank:
                    small = (U[i], U[j], a, b), B
                    break
    K = [(U[i], U[j]) for i, j in core(m, E, width)]
    if not K:
        cap = 1 + S.H * 2**width
        last = patterns(R, cap + 1)
        assert len(last) <= cap
        return K, [expand(S, U, x) for x in last], None
    if small:
        return K, [expand(S, U, x) for x in small[1]], small[0]
    return K, [], None


def expand(S, U, x):
    v = S.fixed.copy()
    v.update({i + 1: b for i, b in zip(U, x, strict=True)})
    return tuple(v[i] for i in range(1, S.H + 1))


def run(S, rule, *, width=0, bank=1, log=None, check=None):
    J = list(S.J)
    if log is None:
        log = []
    F = matching(S.H)
    while 2 * len(J) < 5 * S.H:
        K, W, small = state(S, J, width, bank)
        if not K or small:
            hit = next(
                (y for y in W if holds(y, F) and holds(y, [clause(*h) for h in J])),
                None,
            )
            log.append(
                ("thin" if K else "end", len(J), len(K), len(W), hit is not None, small)
            )
            if hit or not K:
                return hit, tuple(J)
            J.append(small)
        else:
            if check:
                check(S, tuple(J), K)
            b = rule(S.H, tuple(J))
            if (
                type(b) is not tuple
                or len(b) != 4
                or any(type(i) is not int for i in b)
                or b[:2] not in K
                or b[2:] not in pairs
            ):
                return None, tuple(J)
            log.append(("ask", len(J), len(K), b))
            J.append(b)
    raise AssertionError("too many bans")


def decode(base, slots, J):
    """Identify the active clauses by the left incident ban at each switch."""
    cut = len(base.J)
    if len(J) < cut:
        return None
    changed = {i for e, f in zip(base.J, J[:cut], strict=True) if e != f for i in e[:2]}
    active = [r for k, r in zip(base.switched, slots, strict=True) if k - 1 in changed]
    return active


def lift(S, slots, active, x):
    if not holds(x, active):
        return None
    # One deterministic reading of each hinge. The off setting always allows 0.
    p = [int(r in active and not holds(x, [r[:2]])) for r in slots]
    y = S.inject(list(x) + p)
    assert holds(y, matching(S.H)) and holds(y, [clause(*b) for b in S.J])
    return y


def reader(n, *, width=0, bank=1, catalog=None, size_hint=0):
    """Public family parameters only. The selector can refuse if the affine
    computation leaves a residual condition. No negative conclusion follows."""
    slots = template(n) if catalog is None else list(catalog)

    def build(rows):
        return start(
            n, rows, width=width, bank=bank, catalog=slots, size_hint=size_hint
        )

    base = build([])
    old = None

    def choice(H, J):
        nonlocal old
        if H != base.H or len(J) < len(base.J):
            return
        # The cache is just the value at the actual initial sign list.
        if old is None or old[0].J != J[: len(base.J)]:
            active = decode(base, slots, J)
            S = build(active)
            if S.J != J[: len(S.J)]:
                return
            basis = pivots(affine_rows(active))
            x = tuple(reduce_bit(basis, 1 << i) % 2 for i in range(1, n + 1))
            y = lift(S, slots, active, x)
            if y is None:
                return
            old = S, y
        S, y = old
        if not holds(y, [clause(*b) for b in J[len(S.J) :]]):
            return
        K, _, _ = state(S, J, width, 1)
        if K:
            i, j = K[0]
            return i, j, 1 - y[i], y[j]

    return choice
