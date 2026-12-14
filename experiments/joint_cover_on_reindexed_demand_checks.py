"""Joint zero-set test and demand choices on aligned numbered groups.

The input to solve consists only of two check matrices in the same column
order.  At this step the affine rows on W must already vanish at W=-1
in both fields.  The caller is responsible for checking this condition.
"""

from dataclasses import dataclass
from itertools import product


def basis(q, checks, n):
    """Compute a basis of the kernel. A check may be dependent."""
    if n < 1 or q not in (3, 5):
        raise ValueError("positive length and prime three or five required")
    pivots = {}
    for row in checks:
        r = [int(y) % q for y in row]
        if len(r) != n:
            raise ValueError("check has wrong length")
        for i, value in enumerate(r):
            if value:
                if i in pivots:
                    for j, b in pivots[i]:
                        r[j] = (r[j] - value * b) % q
                else:
                    inv = pow(value, -1, q)
                    pivots[i] = [(j, b * inv % q) for j, b in enumerate(r) if b]
                    break
    answers = []
    for j in range(n):
        if j in pivots:
            continue
        v = [int(i == j) for i in range(n)]
        for i in sorted(pivots, reverse=True):
            v[i] = -sum(v[t] * c for t, c in pivots[i] if t > i) % q
        answers.append(tuple(v))
    return tuple(answers)


def representatives(q, rows, n):
    """One per nonzero line, or zero alone for the zero space."""
    if not rows:
        yield (0,) * n
    for start, u in enumerate(rows):
        for tail in product(range(q), repeat=len(rows) - 1 - start):
            v = list(u)
            for a, w in zip(tail, rows[start + 1 :], strict=True):
                if a:
                    v = [(x + a * y) % q for x, y in zip(v, w, strict=True)]
            yield tuple(v)


@dataclass(frozen=True)
class Result:
    dimensions: tuple
    profiles: tuple
    uncovered: int
    pair: tuple | None
    excess: tuple | None


def solve(checks, n):
    """Exhaustive projective-direction test. Time can grow exponentially in ranks."""
    dims = {q: basis(q, checks[q], n) for q in (3, 5)}
    counts = {q: max(1, (q ** len(dims[q]) - 1) // (q - 1)) for q in dims}
    small, big = sorted(dims, key=counts.get)
    little = tuple(representatives(small, dims[small], n))
    zeros = [sum(1 << j for j, w in enumerate(little) if w[i] == 0) for i in range(n)]
    uncovered = 0
    pair = excess = None
    for word in representatives(big, dims[big], n):
        free = (1 << len(little)) - 1
        for i, x in enumerate(word):
            if not x:
                free &= ~zeros[i]
                if not free:
                    break
        uncovered += free.bit_count()
        if free and pair is None:
            other = little[(free & -free).bit_length() - 1]
            u, v = (other, word) if small == 3 else (word, other)
            pair = (u, v)
            excess = tuple((10 * x + 6 * y) % 15 - 1 for x, y in zip(u, v, strict=True))
            assert all(0 <= d <= 13 for d in excess)
    return Result(tuple(map(len, dims.values())), tuple(counts.values()), uncovered, pair, excess)


def assignment(groups, excess):
    """A value at each raw label in an oriented group, in the supplied order."""
    out = {}
    for group, d in zip(groups, excess, strict=True):
        if len(group) != 133 or d not in range(14):
            raise ValueError("not a 133-site bounded count")
        for j, (label, one) in enumerate(group):
            if label in out or one not in (0, 1):
                raise ValueError("repeated label or bad polarity")
            out[label] = int(one) ^ int(j >= 60 + d)
    return out


def centered(groups, projections):
    """Collapse a supplied full indexing of signed groups; verify W=-1."""
    owner = {}
    for i, g in enumerate(groups):
        if len(g) != 133:
            raise ValueError("wrong block size")
        for j, bit in g:
            if j in owner or bit not in (0, 1):
                raise ValueError("bad orientation")
            owner[j] = i, bit
    result = {}
    for q in (3, 5):
        result[q] = []
        for row in projections[q]:
            c = row.get((), 0)
            coeff = [0] * len(groups)
            seen = [0] * len(groups)
            for term, a in row.items():
                if term and a % q:
                    (t,) = term
                    i, b = owner[t]
                    c += a * (1 - b)
                    v = a * (2 * b - 1) % q
                    if seen[i] and v != coeff[i]:
                        raise ValueError("unequal coefficients within group")
                    seen[i] += 1
                    coeff[i] = v
            if any(x not in (0, 133) for x in seen):
                raise ValueError("partially present group")
            if (c + 59 * sum(coeff)) % q:
                raise ValueError("trial does not admit W=-1")
            result[q].append(tuple(coeff))
    return result
