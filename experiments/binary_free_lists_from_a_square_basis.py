"""Recover a full word from prescribed two-letter free lists and a Schur-square certificate."""

from itertools import combinations_with_replacement, product
from math import prod

from full_support_on_regular_column_directions import echelon
from pair_decoder_and_disjoint_column_bases import disjoint_certificate


def det(matrix, prime):
    rows = [list(row) for row in matrix]
    value = 1
    for i in range(len(rows)):
        j = next((j for j in range(i, len(rows)) if rows[j][i] % prime), None)
        if j is None:
            return 0
        if i != j:
            rows[j], rows[i] = rows[i], rows[j]
            value = -value
        pivot = rows[i][i] % prime
        value = value*pivot % prime
        inv = pow(pivot, -1, prime)
        for row in rows[i+1:]:
            c = row[i]*inv % prime
            for k in range(i+1, len(rows)):
                row[k] = (row[k]-c*rows[i][k]) % prime
    return value % prime


def square_weights(columns, rank, prime):
    """Solve sum_j h_ij v_j v_j^T = e_i e_i^T for every pivot at once."""
    n = len(columns)
    system = [[v[a]*v[b] % prime for v in columns]+[int(a == b == i) for i in range(rank)]
              for a, b in combinations_with_replacement(range(rank), 2)]
    reduced, indices = echelon(system, n, prime)
    if any(any(row[n:]) for row in reduced[len(indices):]):
        raise ValueError("free squares do not span all pivot squares")
    weights = [[0]*rank for _ in columns]
    for row, j in zip(reduced, indices):
        weights[j] = row[n:]
    return weights


def minor_sum(columns, weights, rank, prime, required=(), erased=()):
    """Sum the signed product of two minors and a permanent, over compatible subsets."""
    excluded = set(required) | set(erased)
    available = [j for j in range(len(columns)) if j not in excluded]
    t = len(required)
    total = 0
    for mask in range(1 << rank):
        indices = [i for i in range(rank) if mask >> i & 1]
        forms = [sum(v[i] for i in indices) % prime for v in columns]
        factor = prod(forms[j] for j in required) % prime
        if not factor:
            continue
        bordered = [[sum(forms[j]*weights[j][a]*columns[j][b] for j in available) % prime
                     for b in range(rank)] + [weights[j][a] for j in required] for a in range(rank)]
        bordered += [list(columns[j])+[0]*t for j in required]
        sign = -1 if (rank-len(indices)+t) % 2 else 1
        total = (total + sign*factor*det(bordered, prime)) % prime
    return total


def permanent_minor(columns, rank, prime):
    weights = square_weights(columns, rank, prime)
    required, erased = [], []
    value = 1
    for j in range(len(columns)):
        if len(required) == rank:
            break
        without = minor_sum(columns, weights, rank, prime, required, erased+[j])
        if without:
            erased.append(j)
            value = without
        else:
            required.append(j)
    if len(required) != rank or not value:
        raise ArithmeticError("the determinant certificate lost its nonzero coefficient")
    return required


def pure_partners(columns, rank):
    partners = {}
    for j, v in enumerate(columns):
        support = [i for i, a in enumerate(v) if a]
        if len(support) == 1:
            partners.setdefault(support[0], j)
    return partners, [i for i in range(rank) if i not in partners]


def pivot_values(columns, target, letters, prime):
    return [(b-sum(v[i]*a for v, a in zip(columns, letters))) % prime for i, b in enumerate(target)]


def binary_word(columns, target, pivot_bans, pairs, prime):
    """System y + Vx = b, one forbidden pivot per row and two prescribed free choices."""
    rank = len(target)
    if len(pairs) != len(columns) or any(len(pair) != 2 or pair[0] == pair[1] for pair in pairs):
        raise ValueError("each free site needs a pair of distinct letters")
    missing = list(range(rank))
    remaining = list(range(len(columns)))
    repairs = []
    while missing:
        local = [[columns[j][i] for i in missing] for j in remaining]
        partners, unmatched = pure_partners(local, len(missing))
        if not partners:
            break
        repairs.extend((missing[i], remaining[j]) for i, j in partners.items())
        taken = set(partners.values())
        remaining = [j for k, j in enumerate(remaining) if k not in taken]
        missing = [missing[i] for i in unmatched]
    letters = [pair[0] for pair in pairs]
    neighbors = {i: set() for i in missing}
    for j in remaining:
        support = [i for i in missing if columns[j][i]]
        for i in support[1:]:
            neighbors[support[0]].add(i)
            neighbors[i].add(support[0])
    todo = set(missing)
    while todo:
        component = [min(todo)]
        todo.remove(component[0])
        for i in component:
            for k in sorted(neighbors[i] & todo):
                component.append(k)
                todo.remove(k)
        sites = [j for j in remaining if any(columns[j][i] for i in component)]
        reduced = [[columns[j][i] for i in component] for j in sites]
        changing = [sites[j] for j in permanent_minor(reduced, len(component), prime)]
        for chosen in product(*(pairs[j] for j in changing)):
            for j, a in zip(changing, chosen):
                letters[j] = a
            pivots = pivot_values(columns, target, letters, prime)
            if all(pivots[i] != pivot_bans[i] for i in component):
                break
        else:
            raise ArithmeticError("nonzero permanent failed on a binary grid")
    for i, j in reversed(repairs):
        value = (target[i]-sum(v[i]*a for v, a in zip(columns, letters))) % prime
        if value == pivot_bans[i]:
            letters[j] = pairs[j][1]
    pivots = pivot_values(columns, target, letters, prime)
    return tuple(pivots), tuple(letters)


def certified_word(columns, target, banned, prime):
    """Read an unordered original matrix; preserve row dependencies and the actual site order."""
    m = len(columns)
    raw = [[v[i] for v in columns]+[b] for i, b in enumerate(target)]
    reduced, indices = echelon(raw, m, prime)
    r = len(indices)
    if any(row[-1] for row in reduced[r:]):
        return None
    if not r:
        return tuple((b+1) % prime for b in banned)
    physical = list(zip(*(row[:m] for row in reduced[:r])))
    cert = disjoint_certificate(physical, r, prime)
    if cert is None:
        return None
    pivots, _, _ = cert
    pivot_set = set(pivots)
    rest = [j for j in range(m) if j not in pivot_set]
    chart, _ = echelon(([row[j] for j in pivots]+[row[j] for j in rest]+[row[-1]]
                        for row in reduced[:r]), r, prime)
    free = list(zip(*(row[r:-1] for row in chart)))
    pairs = [((banned[j]+1) % prime, (banned[j]+2) % prime) for j in rest]
    y, x = binary_word(free, [row[-1] for row in chart], [banned[j] for j in pivots], pairs, prime)
    result = [0]*m
    for j, a in zip(pivots+rest, y+x):
        result[j] = a
    return tuple(result)


def ternary_words(columns, target, pivot_bans, free_bans):
    """List the whole normalized fiber using only the nonpartner free sites for search."""
    partners, _ = pure_partners(columns, len(target))
    reserved = set(partners.values())
    rest = [j for j in range(len(columns)) if j not in reserved]
    options = [tuple(a for a in range(3) if a != b) for b in free_bans]
    for choice in product(*(options[j] for j in rest)):
        letters = [0]*len(columns)
        for j, a in zip(rest, choice):
            letters[j] = a
        pivots = pivot_values(columns, target, letters, 3)
        if any(v == pivot_bans[i] for i, v in enumerate(pivots) if i not in partners):
            continue
        choices = [[a for a in options[j] if (pivots[i]-columns[j][i]*a) % 3 != pivot_bans[i]]
                   for i, j in partners.items()]
        for values in product(*choices):
            for j, a in zip(partners.values(), values):
                letters[j] = a
            yield tuple(pivot_values(columns, target, letters, 3))+tuple(letters)
