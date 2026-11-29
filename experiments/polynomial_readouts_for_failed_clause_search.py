"""Concrete degree-bounded group queries on actual signed clause indices."""

from itertools import product


def false_corner(row, word, prime):
    value = 1
    for lit in row:
        bit = word >> (abs(lit)-1) & 1
        value = value*(1-bit if lit>0 else bit) % prime
    return value


def first_failure_queries(rows, indices, word, prime):
    """Arithmetic expressions for the block test and all bits of its first failed position."""
    clean = 1
    digits = [0]*(len(indices)-1).bit_length()
    for j, i in enumerate(indices):
        failure = false_corner(rows[i],word,prime)
        first = clean*failure % prime
        for b in range(len(digits)):
            if j >> b & 1:
                digits[b] = (digits[b]+first) % prime
        clean = clean*(1-failure) % prime
    return (1-clean) % prime, digits


def batched_choice(rows, indices, word, prime, degree, batch):
    """Return a genuine failure among an ordered sample, or None, and the number of rounds."""
    assert degree >= 1 and batch >= 1 and indices
    if degree < 3:
        sites = sorted({abs(lit)-1 for i in indices for lit in rows[i]})
        observed = {j: word>>j&1 for j in sites}
        rounds = (len(sites)+batch-1)//batch
        for i in indices:
            if all(observed[abs(lit)-1] != (lit>0) for lit in rows[i]):
                return i, rounds
        return None, rounds
    size = max(1,degree//3)
    blocks = [indices[j:j+size] for j in range(0,len(indices),size)]
    rounds = 0
    for start in range(0,len(blocks),batch):
        queried = blocks[start:start+batch]
        rounds += 1
        # The first round requests only the nonempty-block predicates.
        nonempty = [first_failure_queries(rows, group, word, prime)[0] for group in queried]
        if any(nonempty):
            group = queried[nonempty.index(1)]
            _, digits = first_failure_queries(rows,group,word,prime)
            position = sum(v<<j for j,v in enumerate(digits))
            return group[position], rounds+(len(digits)+batch-1)//batch
    return None, rounds


def coefficients(values, prime):
    table = list(values)
    for j in range((len(table)-1).bit_length()):
        for mask in range(len(table)):
            if mask>>j&1:
                table[mask] = (table[mask]-table[mask^(1<<j)]) % prime
    return table


def degree_of(values, prime):
    return max((mask.bit_count() for mask,c in enumerate(coefficients(values,prime)) if c),default=0)


def query_partitions(n, prime, degree):
    """All one-symbol partitions at small size, modulo relabeling of the outcomes."""
    masks = [s for s in range(1,1<<n) if s.bit_count() <= degree]
    occupied = [[j for j,m in enumerate(masks) if x & m == m] for x in range(1<<n)]
    result = set()
    for weights in product(range(prime), repeat=len(masks)):
        cells = [0]*prime
        for x, incidence in enumerate(occupied):
            cells[sum(weights[j] for j in incidence) % prime] |= 1<<x
        result.add(tuple(sorted(cell for cell in cells if cell)))
    return result
