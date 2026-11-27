"""Exact raw phase comparisons, hidden-majority witnesses and coherent shell bounds."""

from fractions import Fraction
from itertools import combinations, product

from affine_signature_advice import Formula, false_clause, value


def row_mask(indices):
    return sum(1 << i for i in indices)


def parity(x):
    return x.bit_count() % 2


def signs(rows, word):
    return [parity(row & word) for row in rows]


def hashes(n, rows):
    differences = {a ^ b for a, b in combinations(rows, 2) if a & b}
    labels = []
    for site in range(n):
        forbidden = set()
        for diff in differences:
            if diff.bit_length() - 1 != site:
                continue
            x = 0
            for i, label in enumerate(labels):
                if diff & (1 << i):
                    x ^= label
            forbidden.add(x)
        chosen = 0
        while chosen in forbidden:
            chosen += 1
        labels.append(chosen)
    colors = []
    for row in rows:
        color = 0
        for i, label in enumerate(labels):
            if row & (1 << i):
                color ^= label
        colors.append(color)
    for i, j in combinations(range(len(rows)), 2):
        assert colors[i] != colors[j] or rows[i] & rows[j] == 0
    depth = max(labels).bit_length()
    shifts = [sum(parity(label & v) << i for i, label in enumerate(labels))
              for v in range(1 << depth)]
    return colors, shifts


def walsh(values):
    values = list(values)
    width = 1
    while width < len(values):
        for begin in range(0, len(values), 2 * width):
            for j in range(begin, begin + width):
                left, right = values[j], values[j + width]
                values[j], values[j + width] = left + right, left - right
        width *= 2
    return values


def read_phase(table):
    # Gaussian integer amplitudes of H applied to the i^table phase.
    real = walsh([(1, 0, -1, 0)[v % 4] for v in table])
    imag = walsh([(0, 1, 0, -1)[v % 4] for v in table])
    support = [i for i, (a, b) in enumerate(zip(real, imag)) if a or b]
    assert len(support) == 1
    i = support[0]
    assert real[i] ** 2 + imag[i] ** 2 == len(table) ** 2
    return i


def raw_clauses(n, rows, hidden):
    formula = Formula()
    formula.sites = n
    for row, sign in zip(rows, signs(rows, hidden)):
        sites = [i + 1 for i in range(n) if row & (1 << i)]
        formula.relation(sites, lambda a, b, c: a ^ b ^ c == sign)
    return formula.clauses


def raw_phase_control():
    n = 6
    rows = [row_mask(t) for t in combinations(range(n), 3)]
    colors, shifts = hashes(n, rows)
    reference = [sum(false_clause(u, c) for c in raw_clauses(n, rows, 0)) for u in range(1 << n)]
    for hidden in range(1 << n):
        clauses = raw_clauses(n, rows, hidden)
        raw = [sum(false_clause(u, c) for c in clauses) for u in range(1 << n)]
        assert [i for i, v in enumerate(raw) if not v] == [hidden]
        g = [v - base for v, base in zip(raw, reference)]
        assert read_phase(g) == 0  # Full rank but A^T A=0.
        buckets = []
        for u in range(1 << n):
            projected = walsh([g[u ^ shift] for shift in shifts])
            assert all(v % len(shifts) == 0 for v in projected)
            buckets.append([v // len(shifts) for v in projected])
        ans = {color: read_phase([table[color] for table in buckets]) for color in set(colors)}
        recovered = [parity(ans[c] & (row & -row)) for row, c in zip(rows, colors)]
        assert recovered == signs(rows, hidden)
        assert [u for u in range(1 << n) if signs(rows, u) == recovered] == [hidden]
    # Connect two full blocks at site five, retaining full rank and zero Gram.
    joined = rows + [row_mask(t) for t in combinations(range(5, 11), 3)]
    assert len({tuple(signs(joined, u)) for u in range(1 << 11)}) == 1 << 11
    for site in range(11):
        column = 0
        for row in joined:
            if row & (1 << site):
                column ^= row
        assert column == 0
    return len(rows), len(set(colors)), len(shifts)


def majority_layout():
    n = 4
    rows = [row_mask(t) for t in combinations(range(n), 3)]
    scopes = [[abs(i) for i in clause] for clause in raw_clauses(n, rows, 0)]
    f = Formula()
    shares = [[f.fresh() for _ in range(3)] for _ in range(n)]
    by_site = {}
    for triple in shares:
        for site in triple:
            partners = [f.fresh(), f.fresh()]
            by_site[site] = partners
            f.relation((site, *partners), lambda x, y, z: x == y == z)
    occurrences = []
    for scope in scopes:
        outs = []
        for i in scope:
            out = f.fresh()
            for left, right in combinations(shares[i - 1], 2):
                f.add(-left, -right, out)
                f.add(left, right, -out)
            outs.append(out)
        occurrences.append(outs)
    old_clauses = [
        [tuple(out if lit > 0 else -out for out, lit in zip(outs, clause))
         for outs, clause in zip(occurrences, raw_clauses(n, rows, hidden))]
        for hidden in range(1 << n)
    ]
    assert all([[abs(lit) for lit in c] for c in raw_clauses(n, rows, h)] == scopes
               for h in range(1 << n))
    counts = [0] * (1 << n)
    for share in range(1 << (3 * n)):
        u = sum((sum(value(share, site) for site in group) >= 2) << j
                for j, group in enumerate(shares))
        physical = share
        for site, partners in by_site.items():
            if value(share, site):
                physical |= sum(1 << (i - 1) for i in partners)
        for scope, outs in zip(scopes, occurrences):
            physical |= sum(value(u, i) << (out - 1) for i, out in zip(scope, outs))
        assert not any(false_clause(physical, c) for c in f.clauses)
        counts[u] += 1
        if all(len({value(share, site) for site in group}) == 1 for group in shares):
            for hidden, clauses in enumerate(old_clauses):
                assert sum(false_clause(physical, c) for c in clauses) == sum(signs(rows, u ^ hidden))
        else:
            assert not any(false_clause(physical, c) for c in old_clauses[u])
    assert counts == [4 ** n] * (1 << n)
    return f.sites, counts[0]


def shell_control():
    n = 6
    end = (1 << n) - 1
    # Coherent two-direction coin. One physical bit changes per step.
    state = {(0, 0): 1}
    time_cost = Fraction(0)
    for t in range(n + 2):
        norm = sum(v * v for v in state.values())
        assert norm == 1 << t
        time_cost += Fraction(sum(v * v for (x, _), v in state.items() if x not in (0, end)), norm)
        new = {}
        for (x, coin), v in state.items():
            for out_coin in (0, 1):
                y = x ^ (1 << ((t + out_coin) % n))
                key = y, out_coin
                new[key] = new.get(key, 0) + v * (-1) ** (coin * out_coin)
        state = new
    hit = Fraction(sum(v * v for (x, _), v in state.items() if x == end), 1 << (n + 2))
    assert hit > 0 and time_cost >= (n - 1) * hit
    for k in range(1, n + 1):
        path = [(1 << min(j, n)) - 1 for j in range(0, n + k, k)]
        assert path[-1] == end and all((a ^ b).bit_count() <= k for a, b in zip(path, path[1:]))
        assert sum(x not in (0, end) for x in path[:-1]) == (n - 1) // k
    return hit, time_cost


if __name__ == "__main__":
    print("Rows, matching colors, filter translations", raw_phase_control())
    print("Majority physical sites and representatives per signing", majority_layout())
    print("Coherent arrival probability and integrated violation probability", shell_control())
