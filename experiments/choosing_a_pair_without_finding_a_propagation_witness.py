"""Try actual clause-based choices at the safe deletion step of r1854.

One-based CNF names.  Unknown is distinct from proving a pattern safe.
The input here is the decoded Boolean matrix plus its binary history.
The propagation test never gets its candidate overwrite for free.
"""

from collections import defaultdict
from itertools import combinations, product
from math import isqrt


def restrict(rows, values):
    return [
        tuple(x for x in row if abs(x) not in values)
        for row in rows
        if not any(values.get(abs(x)) == (x > 0) for x in row)
    ]


def conflict(rows, values=None):
    """Only unit propagation, including repeated units."""
    values = {} if values is None else dict(values)
    while True:
        rows = restrict(rows, values)
        if () in rows:
            return True
        bits = [row[0] for row in rows if len(row) == 1]
        if not bits:
            return False
        values = {abs(x): int(x > 0) for x in bits}
        if any(values[abs(x)] != (x > 0) for x in bits):
            return True


def pr(rows, bad, assign):
    """Buss and Thapen Def. 1.12, evaluated on the current source."""
    if not any(i in assign and assign[i] != v for i, v in bad.items()):
        return False
    old = restrict(rows, bad)
    return all(
        conflict(old, {abs(x): int(x < 0) for x in row})
        for row in restrict(rows, assign)
    )


def try_overwrites(n, rows, eligible, extra=0):
    """Exhaustive up to a fixed discrepancy. None is inconclusive."""
    assert extra >= 0
    for i, j in eligible:
        for a, b in product(range(2), repeat=2):
            bad = {i: a, j: b}
            for k in range(extra + 1):
                for W in combinations([t for t in range(1, n + 1) if t not in bad], k):
                    for bits in product(range(2), repeat=k + 2):
                        # Assigning an omitted query coordinate its bad value
                        # needs care for RUP. Include every partial domain.
                        for use in ((0,), (1,), (0, 1)):
                            tau = dict(zip(W, bits[2:], strict=True))
                            for u in use:
                                tau[(i, j)[u]] = bits[u]
                            if pr(rows, bad, tau):
                                return (i, j, a, b), tau
    return None


def pivots(rows):
    """Literal names start at 1. Bit 0 stores the right side."""
    basis = {}
    for word in rows:
        while word:
            pivot = word.bit_length() - 1
            if pivot not in basis:
                basis[pivot] = word
                break
            word ^= basis[pivot]
    return basis


def reduce_bit(basis, word):
    out = 0
    while word:
        i = word.bit_length() - 1
        if i in basis and i > 0:
            word ^= basis[i]
        else:
            out |= 1 << i
            word ^= 1 << i
    return out


def affine_rows(rows):
    """Take the affine hull of each individual relation on at most 3 bits."""
    tables = defaultdict(set)
    for row in rows:
        if any(-lit in row for lit in row):
            continue
        scope = sum(1 << i for i in {abs(x) for x in row})
        assert scope.bit_count() <= 3
        tables[scope].add(sum(1 << (-lit) for lit in set(row) if lit < 0))
    for scope, absent in tables.items():
        allowed = []
        word = scope
        while True:
            if word not in absent:
                allowed.append(word)
            if not word:
                break
            word = (word - 1) & scope
        if not allowed:
            yield 1
            return
        word = scope
        while word:
            u = (allowed[0] & word).bit_count() % 2
            if all((z & word).bit_count() % 2 == u for z in allowed):
                yield word | u
            word = (word - 1) & scope


def choose(rows, eligible):
    """Find a missing pair in the global affine solution space, if any."""
    B = pivots(affine_rows(rows))
    if 0 in B:
        return None
    memo = {}
    for i, j in eligible:
        for p in (i, j):
            if p not in memo:
                memo[p] = reduce_bit(B, 1 << p)
        x, y = memo[i], memo[j]
        if x < 2:
            return i, j, x ^ 1, 0
        if y < 2:
            return i, j, 0, y ^ 1
        if x ^ y < 2:
            return i, j, 0, x ^ y ^ 1
    return None


def forbidden(i, j, a, b):
    return (i * (1 - 2 * a), j * (1 - 2 * b))


def parity(e, rhs):
    return [
        tuple(i * (1 - 2 * v) for i, v in zip(e, values, strict=True))
        for values in product(range(2), repeat=3)
        if sum(values) % 2 != rhs
    ]


def parse(text):
    return tuple(tuple(int(u[j : j + 2]) for j in (0, 2, 4)) for u in text.split())


# Indexed from zero inside each constant block. The first five positions
# have pairwise distance at least three in its primal graph.
FREE = parse("""
001732 003457 004650 010522 010931 012348 021556 023545 030659 031229
033343 041830 042127 053945 064052 064655 072957 073054 073136 081334
082038 083137 091617 091825 101323 103546 104953 112232 112542 114154
121647 134243 143038 143240 152750 152848 163853 174559 182858 193344
193537 203339 204150 214255 222426 235459 244351 254956 263747 275253
284755 344456 364452 395758 404851
""")
FIXED = parse("""
000942 001036 003865 013548 013945 016077 020664 020778 022866 030523
031840 033168 040819 042659 044662 051628 052273 061175 066870 072274
073150 081627 087079 092364 094648 101152 103240 114458 121827 123072
124352 132767 135171 135373 141849 143869 151741 153358 153440 164761
172536 175051 192049 195253 206876 207477 213033 215062 215354 222965
232463 235767 244155 244975 256073 263544 263678 283342 293768 294872
304559 313569 326079 326176 345466 345675 374256 374557 384758 396178
414346 425579 435766 445574 476477 515677 546369 596571 626776 637071
""")


def make(source, master_count, opposite=0):
    """Embed any proper 3-CNF while leaving the input masters free.

    Each connector has five ports. The first four are always the same.
    Two XOR rows transmit one occurrence via a fresh intermediate bit.
    """
    H = 4
    xor = []

    def block(template):
        nonlocal H
        size = 80 if template == FIXED else 60
        x = tuple(range(1, 5)) + tuple(range(H + 1, H + size - 3))
        H += size - 4
        xor.extend(tuple(x[j] for j in e) for e in template)
        return x[4]

    a, b = block(FIXED), block(FIXED)
    master = [block(FREE) for _ in range(master_count)]
    clauses = []
    for c in source:
        assert len(c) == len({abs(x) for x in c}) == 3
        row = []
        for x in c:
            i = master[abs(x) - 1]
            y, z = block(FREE), block(FREE)
            xor.extend([(i, y, block(FIXED)), (y, z, block(FIXED))])
            row.append(z if x > 0 else -z)
        clauses.append(tuple(row))

    # Change every active sign when opposite is set. Before sign changes
    # b alone is complemented. Hence a+b=1 in all genuine assignments.
    def sign(i):
        return 1 - 2 * ((i == b) ^ opposite)

    rows = [tuple(sign(abs(x)) * x for x in c) for c in clauses]
    for e in xor:
        rows.extend(parity(e, sum(sign(i) < 0 for i in e) % 2))
    n = H
    s = isqrt((max(H, len(rows)) - 1) // 2) + 1
    H = 2 * s * s
    assert H >= len(rows)
    history = [(-z, p) for z in range(n + 1, H + 1) for p in (a, b)]
    history.append((-a, -b))
    return n, H, a, b, rows, history, master


def recover_from_witness(n, H, rows, history, bad, tau):
    """Only intended for the program above. Same cost if the call is dead."""
    assert pr(rows + history, bad, tau)
    omitted = sorted(set(range(1, n + 1)) - tau.keys())
    assert len(omitted) <= 2
    for bits in product(range(2), repeat=len(omitted)):
        word = (
            dict.fromkeys(range(n + 1, H + 1), 0)
            | dict(tau)
            | dict(zip(omitted, bits, strict=True))
        )
        if not restrict(rows + history, word):
            return word
    raise AssertionError("no completion of a certified overwrite")


def decoded(rows, history, eligible):
    """r1854 uses zero-based positions, our Boolean rows start at one."""
    A = [forbidden(i + 1, j + 1, u, v) for i, j, u, v in history]
    move = choose(list(rows) + A, ((i + 1, j + 1) for i, j in eligible))
    if move is not None:
        i, j, u, v = move
        return i - 1, j - 1, u, v


def as_given(D, Z, J, table, eligible, tuples, earlier):
    """Callback for keeping_one_solution_by_deleting_a_single_pair_pattern.on_print.

    Re-read the program. No assignment, release, or origin labels needed.
    Only returns a move with an affine inconsistency on the decoded input.
    """
    from keeping_one_unseen_release_in_the_ternary_strip import identify
    from recovering_the_clause_matrix_of_a_single_ternary_strip import recover

    R = recover(D)
    if not R or not (data := identify(R.program)):
        return None
    back = {name: key for key, name in table.items()}
    return decoded(data[0].M.rows, [back[k] for k in J], eligible)
