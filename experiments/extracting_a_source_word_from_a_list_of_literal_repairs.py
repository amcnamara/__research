"""Two operations used in lifting the one-substitution test to polynomial lists.

A repair is a dictionary from new to old sites, using signed old names
or the Python booleans for constants. Missing entries copy their own site.
All positions are one-based, before any signed relabelling of the formula.
"""


def successors(side):
    n = side**2

    def get(v):
        x, y = divmod(v, side)
        out = {(v + 1) % n}
        for sign in (-1, 1):
            for unit in (0, 1):
                out.add(((x + sign * (2 * y + unit)) % side) * side + y)
                out.add(x * side + ((y + sign * (2 * x + unit)) % side))
        return out - {v}

    return get


class Landmarks:
    def __init__(self, n):
        self.span = 4 * margin(n) + 20
        self.size = 2 * n.bit_length() * self.span

    def __contains__(self, i):
        return 0 <= i < self.size

    def __getitem__(self, i):
        if i not in self:
            raise KeyError(i)
        return divmod(i // self.span, 2)


def margin(n):
    return 4160 + n.bit_length() ** 2


def layout(m):
    """Index-level version. No table of n^4 gates is needed to test placement."""
    side = (1 << 18) * (m + 1)
    n = side * side
    K = margin(n)
    L = Landmarks(n)
    start = L.size
    pairs = {t: (start + t, start + t + side + 2) for t in range(1, m + 1)}
    start += m + side + 3
    T = {}
    for t in range(1, m + 1):
        for _ in range(K + 100):
            T[((start, start + 1, start + 2), start + 3)] = t
            start += 4
    Q = [(j, j + 1, j + 2, j + 3) for j in range(start, start + 4 * (K + 100), 4)]
    assert start + 4 * (K + 100) < n // 10
    return n, pairs, T, Q, L, successors(side)


def budgets(n, entries):
    """Asymptotic proof constants. If the check fails the general
    reduction uses finite brute force on the original source instead.
    """
    if entries < 1:
        raise ValueError("positive list length required")
    t, r, g = 156, 12, 1923
    frozen = 104 + t * (1 << t) * entries.bit_length()
    d = 4 * frozen
    active = 2000 * (100 + d)
    masks = d + 16 * (active + 7)
    steps = 2 * masks + g * (frozen + r * masks) + 1 + g * r + (g * r) ** 2
    return margin(n) >= 180 * d, steps


def table(D, linear, name):
    """All old positions are functions of at most eight independent formal
    letters. Include even formal inputs violating the old primary rows.
    """
    if isinstance(name, bool):
        return (), int(name)
    if not isinstance(name, int) or not 0 < abs(name) <= D.H:
        raise ValueError("old name")
    k = abs(name)
    if k > D.N:
        return (), int(name < 0)
    if k in linear:
        coeffs = (linear[k],)
        phase = 0
    else:
        _, a = D.gates[k]
        coeffs = tuple(linear[abs(t)] for t in a)
        phase = sum(1 << i for i, t in enumerate(a) if t < 0)
    mask = 0
    for c in coeffs:
        mask |= c
    labels = []
    while mask:
        least = mask & -mask
        labels.append(least.bit_length())
        mask ^= least
    assert len(labels) <= 8
    val = 0
    for j in range(1 << len(labels)):
        w = sum(1 << (l - 1) for i, l in enumerate(labels) if (j >> i) & 1)
        x = sum(((w & c).bit_count() & 1) << i for i, c in enumerate(coeffs)) ^ phase
        bit = (x.bit_count() > len(coeffs) // 2) ^ (name < 0)
        val |= bit << j
    return tuple(labels), val


def possible(truth, partial):
    labels, T = truth
    if not labels:
        return T
    first = None
    for code in range(1 << len(labels)):
        if any(
            partial[x] != ((code >> i) & 1)
            for i, x in enumerate(labels)
            if x in partial
        ):
            continue
        bit = (T >> code) & 1
        if first is not None and bit != first:
            return None
        first = bit
    assert first is not None
    return first


def collect(expressions, budget, log):
    """Whenever a term is still undetermined, a sufficient partial
    assignment must meet its remaining support. Try both bits there.
    """
    stack = [{}]
    seen = set()
    while stack:
        p = stack.pop()
        key = frozenset(p.items())
        if key in seen:
            continue
        seen.add(key)
        log[0] += 1
        values = []
        for T in expressions:
            b = possible(T, p)
            if b is not None:
                values.append(b)
                continue
            if len(p) < budget:
                stack.extend(p | {x: t} for x in T[0] if x not in p for t in (0, 1))
            break
        else:
            log[1] += 1
            yield values


def candidates(D, pairs, repair, budget, log):
    linear = {site: f for f, site in D.forms.items()}
    sites = []
    for t in range(1, D.m + 1):
        i = 1 << (D.m + pairs[t][0])
        sites.extend((D.forms[i], D.forms[i ^ (1 << (t - 1))]))
    seen = {s: table(D, linear, repair.get(s, s)) for s in set(sites)}
    for w in collect([seen[s] for s in sites], budget, log):
        yield {t: w[2 * t - 2] ^ w[2 * t - 1] for t in range(1, D.m + 1)}


def solve(D, pairs, entries, budget, decode, verify, log):
    """The caller knows the constructed source indices. Use no old
    assignment and no oracle for success of a purported repair.
    """
    for entry in entries:
        for primary in candidates(D, pairs, entry, budget, log):
            witness = decode(primary)
            if verify(witness):
                return witness
