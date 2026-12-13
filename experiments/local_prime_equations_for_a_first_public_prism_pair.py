"""Read local affine consequences on a signed proper CNF before proposing a pair.

No switch locations or carrier names are supplied. A positive return is always
checked, and None is inconclusive. The prime-two option is a comparator.
"""
from collections import Counter, defaultdict
from itertools import combinations, product


def pins(clauses):
    """Fix the sole surviving record on a scope with seven forbidden corners."""
    forbidden = defaultdict(set)
    for row in clauses:
        names = tuple(sorted(map(abs, row)))
        if len(names) != 3 or names[0] <= 0 or len(set(names)) != 3:
            raise ValueError("signed proper triple required")
        forbidden[names].add(tuple(int(-i in row) for i in names))
    ans = {}
    for names, blocked in forbidden.items():
        if len(blocked) == 8:
            return None
        if len(blocked) == 7:
            only, = set(product((0, 1), repeat=3)) - blocked
            for i, x in zip(names, only):
                if ans.setdefault(i, x) != x:
                    return None
    return ans


def reduce_rows(clauses, fixed):
    """Unit propagation. The output contains no sign of a fixed site."""
    fixed = dict(fixed)
    while True:
        n = len(fixed)
        remaining = []
        for row in clauses:
            if any(fixed.get(abs(l)) == int(l > 0) for l in row):
                continue
            small = tuple(l for l in row if abs(l) not in fixed)
            if not small:
                return None
            if len(small) == 1:
                fixed[abs(small[0])] = int(small[0] > 0)
            else:
                remaining.append(small)
        if len(fixed) == n:
            return fixed, remaining
        clauses = remaining


def subtract(row, basis, scale, p):
    for i, x in basis.items():
        v = (row.get(i, 0) - scale*x) % p
        if v:
            row[i] = v
        else:
            row.pop(i, None)


def independent(rows, p):
    pivots = {}
    for row in rows:
        while row:
            i = max(row)
            old = pivots.get(i)
            if old is None:
                inv = pow(row[i], -1, p)
                pivots[i] = {j: v*inv % p for j, v in row.items()}
                break
            subtract(row, old, row[i], p)
    return pivots


def identities(scope, clauses, p):
    """All affine identities of the induced relation, given by a basis."""
    def assignments():
        for word in product((0, 1), repeat=len(scope)):
            a = dict(zip(scope, word))
            if all(any(a[abs(l)] == int(l > 0) for l in row) for row in clauses):
                yield {0: 1, **{i: 1 for i in scope if a[i]}}
    basis = independent(assignments(), p)
    for free in sorted(set((0, *scope)) - basis.keys()):
        f = {free: 1}
        for i, row in sorted(basis.items()):
            x = -sum(a*f.get(j, 0) for j, a in row.items()) % p
            if x:
                f[i] = x
        yield f


def neighborhoods(residual):
    """Extend each name to one witnessed exactly-one scope if available."""
    binary = {frozenset(-l for l in row) for row in residual if len(row) == 2}
    carriers = {}
    by_scope = defaultdict(list)
    for row in residual:
        by_scope[tuple(sorted(map(abs, row)))].append(row)
        if len(row) == 3 and all(frozenset(pair) in binary for pair in combinations(row, 2)):
            names = tuple(sorted(map(abs, row)))
            for i in names:
                carriers[i] = min(names, carriers.get(i, names))
    scopes = {tuple(sorted({j for i in group for j in carriers.get(i, (i,))}))
              for group in by_scope}
    for scope in sorted(scopes):
        rows = [row for arity in (2, 3) for key in combinations(scope, arity)
                for row in by_scope.get(key, ())]
        yield scope, rows


def one_hot_rows(clauses):
    binary = {frozenset(-l for l in row) for row in clauses if len(row) == 2}
    return [r for r in clauses if len(r) == 3 and
            all(frozenset(pair) in binary for pair in combinations(r, 2))]


def project_carriers(rows, rank, expressions, prime):
    """Possible local Boolean records, retaining all external linear solutions."""
    for row in one_hot_rows(rows):
        possible = []
        for chosen in row:
            val = {abs(l): int((l > 0) == (l == chosen)) for l in row}
            trial = []
            for name, x in val.items():
                i = rank[name]
                e = expressions.get(i, {i: 1}).copy()
                subtract(e, {0: x}, 1, prime)
                trial.append(e)
            if 0 not in independent(trial, prime):
                possible.append(val)
        yield row, possible


def affine_step(clauses, prime, *, integral=False):
    """One elimination. Set integral=True to project to authentic carrier words."""
    if prime not in (2, 3):
        raise ValueError("field")
    start = pins(clauses)
    view = reduce_rows(clauses, start) if start is not None else None
    if view is None:
        return None
    fixed, residual = view
    freq = Counter(abs(l) for row in residual for l in row)
    names = [0] + sorted(freq, key=lambda x: (-freq[x], x))
    rank = {i: j for j, i in enumerate(names)}
    rows = ({rank[i]: a for i, a in f.items()}
            for scope, sub in neighborhoods(residual)
            for f in identities(scope, sub, prime))
    basis = independent(rows, prime)
    if 0 in basis:
        return None
    expressions = {}
    for i, row in sorted(basis.items()):
        f = {j: (-v) % prime for j, v in row.items() if j != i}
        for j in list(f):
            if j in expressions:
                subtract(f, expressions[j], -f.pop(j), prime)
        expressions[i] = f
        if f.keys() <= {0}:
            val = f.get(0, 0)
            if val > 1:
                return None
            fixed[names[i]] = val
    if integral:
        for _, possible in project_carriers(residual, rank, expressions, prime):
            if not possible:
                return None
            if len(possible) == 1:
                for i, x in possible[0].items():
                    if fixed.setdefault(i, x) != x:
                        return None
    return reduce_rows(residual, fixed)


def read(clauses, *, prime=3, integral=False):
    """Return a checked satisfying word. Project whole carriers only if requested."""
    clauses = tuple(map(tuple, clauses))
    result = affine_step(clauses, prime, integral=integral)
    if result is None:
        return None
    fixed, remainder = result
    if remainder:
        return None
    word = {abs(l): fixed.get(abs(l), 0) for row in clauses for l in row}
    if all(any(word[abs(l)] == int(l > 0) for l in row) for row in clauses):
        return word
    return None
