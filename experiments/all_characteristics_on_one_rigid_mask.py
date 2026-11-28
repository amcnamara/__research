"""Raw parity-prefix sections and prime-blind signed-integer consistency."""
from itertools import combinations, product


def dot(mask, word):
    return (mask & word).bit_count() & 1


def majority(triple):
    return int(triple.bit_count() >= 2)


def check_local_sections():
    rows = {}
    for mask in range(8):
        for bit in range(2):
            values = {dot(mask, r): r for r in range(8) if majority(r) == bit}
            assert set(values) == ({0, 1} if mask else {0})
            for label, rep in values.items():
                rows[mask, bit, label] = rep
    prefixes = 0
    for mask in range(1, 64):
        pair = (mask & 7, mask >> 3)
        pivot = 0 if pair[0] else 1
        for initial, target in product(range(2), repeat=2):
            tables = [[] for _ in range(6)]
            for x, y in product(range(2), repeat=2):
                value = initial
                for pos, (block_mask, bit) in enumerate(zip(pair, (x, y))):
                    desired = (target ^ initial) if pos == pivot else 0
                    word = rows[block_mask, bit, desired]
                    assert majority(word) == bit
                    for index in range(3):
                        value ^= ((word & block_mask) >> index) & 1
                        tables[3*pos + index].append(value)
                assert value == target
            for table in tables:
                # Integer mixed derivative, covering every characteristic.
                assert table[0] - table[1] - table[2] + table[3] == 0
                assert len(set(table)) == 1 or table[0] == table[1] or table[0] == table[2]
                prefixes += 1
    return prefixes


def integer_feasible(matrix, rhs):
    """Diagonalize by unimodular row/column operations, carrying the target."""
    rows = [r[:] for r in matrix]
    b = rhs[:]
    n, m = len(rows), len(rows[0])
    k = 0
    while k < min(n, m):
        positions = ((i, j) for i in range(k, n) for j in range(k, m) if rows[i][j])
        pos = min(positions, key=lambda ij: abs(rows[ij[0]][ij[1]]), default=None)
        if pos is None:
            break
        i, j = pos
        rows[k], rows[i] = rows[i], rows[k]
        b[k], b[i] = b[i], b[k]
        for row in rows:
            row[k], row[j] = row[j], row[k]
        while True:
            i = next((i for i in range(k+1, n) if rows[i][k]), None)
            if i is not None:
                q = rows[i][k] // rows[k][k]
                rows[i] = [x - q*y for x, y in zip(rows[i], rows[k])]
                b[i] -= q*b[k]
                if rows[i][k]:
                    rows[k], rows[i] = rows[i], rows[k]
                    b[k], b[i] = b[i], b[k]
                continue
            j = next((j for j in range(k+1, m) if rows[k][j]), None)
            if j is None:
                break
            q = rows[k][j] // rows[k][k]
            for row in rows:
                row[j] -= q*row[k]
            if rows[k][j]:
                for row in rows:
                    row[k], row[j] = row[j], row[k]
        if b[k] % rows[k][k]:
            return False
        k += 1
    return not any(b[k:])


def marginal_test(scopes, records, sizes, pins):
    """The solver sees local tables and pin labels only."""
    filtered = [[w for w in table if all(pins.get(e, x) == x for e, x in zip(scope, w))]
                for scope, table in zip(scopes, records)]
    if any(not table for table in filtered):
        return False
    columns = [(i, w) for i, table in enumerate(filtered) for w in table]
    rows, rhs = [], []
    for i in range(len(scopes)):
        rows.append([int(t == i) for t, _ in columns])
        rhs.append(1)
    for e, size in enumerate(sizes):
        uses = [i for i, scope in enumerate(scopes) if e in scope]
        for i in uses[1:]:
            first = uses[0]
            for x in range(size):
                row = [0]*len(columns)
                for j, (t, w) in enumerate(columns):
                    if t in (first, i) and w[scopes[t].index(e)] == x:
                        row[j] = 1 if t == i else -1
                rows.append(row)
                rhs.append(0)
    return integer_feasible(rows, rhs)


def group_fixture(q, charges):
    edges = list(combinations(range(4), 2))
    # Per-variable symbol names may reverse or translate independently.
    names = [[((1 if i%2 else -1)*x + i+1) % q for x in range(q)] for i in range(len(edges))]
    scopes, records = [], []
    for v, residue in enumerate(charges):
        scope = [i for i, e in enumerate(edges) if v in e]
        allowed = []
        for w in product(range(q), repeat=len(scope)):
            total = sum((1 if edges[i][0] == v else -1)*names[i][x] for i, x in zip(scope, w))
            if total % q == residue:
                allowed.append(w)
        scopes.append(scope)
        records.append(allowed)
    return scopes, records, [q]*len(edges)


def check_group_networks():
    pin_tests = fixtures = 0
    for q in (2, 3, 4, 5):
        for charges in [(1, 0, q-1, 0), (1, 0, 0, 0)]:
            scopes, records, sizes = group_fixture(q, charges)
            all_words = [w for w in product(range(q), repeat=len(sizes))
                         if all(tuple(w[i] for i in s) in table for s, table in zip(scopes, records))]
            assert marginal_test(scopes, records, sizes, {}) == bool(all_words)
            # All one-coordinate label settings occur in the local tables even on NO.
            for scope, table in zip(scopes, records):
                for j in range(len(scope)):
                    assert {w[j] for w in table} == set(range(q))
            if all_words:
                pins = {}
                for e in range(len(sizes)):
                    passing = []
                    for a in range(q):
                        proposal = pins.copy()
                        proposal[e] = a
                        found = marginal_test(scopes, records, sizes, proposal)
                        assert found == any(all(w[i] == x for i, x in proposal.items()) for w in all_words)
                        pin_tests += 1
                        if found:
                            passing.append(a)
                    pins[e] = passing[-1]
                assert tuple(pins.values()) in all_words
            fixtures += 1
    return fixtures, pin_tests


def rank_mod(rows, p):
    pivots = {}
    for row in rows:
        row = row[:]
        for j in sorted(pivots):
            if row[j]:
                mult = row[j]
                row = [(v - mult*a) % p for v, a in zip(row, pivots[j])]
        j = next((i for i, a in enumerate(row) if a), None)
        if j is not None:
            unit = pow(row[j], -1, p)
            pivots[j] = [(unit*a) % p for a in row]
    return len(pivots)


def check_visible_degrees():
    n, tests = 6, 0
    for p, weight in product((2, 3, 5, 7), range(n+1)):
        witness = (1 << weight) - 1
        words = [h | (dot(h, witness) << n) for h in range(1 << n)]
        expected = 1 if p == 2 else max(1, (weight+2)//2)
        for degree in range(expected+1):
            terms = [t for t in range(1 << (n+1)) if t.bit_count() <= degree]
            rows = [[int((x & t) == t) for t in terms] for x in words]
            assert (rank_mod(rows, p) < len(terms)) == (degree == expected)
            tests += 1
    return tests



if __name__ == "__main__":
    print("Visible mask evaluation-matrix rank tests over four fields:", check_visible_degrees())
    print("One-bit prefix functions for all local masks and both output signs:", check_local_sections())
    print("Unlabelled charge networks and checked prefix-pin integer systems:", *check_group_networks())
