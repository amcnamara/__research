"""A sparse certificate on the same signed numbered labels as the field tests.

The table format is that of modular_transport_from_three_diagonal_bits.
The tables are necessary conditions. Missing scopes give no information.
A support lists distinct diagonal indices or (index, desired bit) pairs.
"""
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations, product

from modular_transport_from_three_diagonal_bits import EmptyTable, reduce_tables


def literals(support):
    return tuple((x, 1) if isinstance(x, int) else tuple(x) for x in support)


class Local:
    """Pointwise consequences on scopes of size at most three."""

    def __init__(self, tables):
        self.free, self.fixed = reduce_tables(tables)

    def implies(self, scope, test):
        free = tuple(sorted(j for j in scope if j not in self.fixed))
        good = self.free.get(free)
        if good is None:
            good = product((0, 1), repeat=len(free))
        for v in good:
            if not test(*(self.fixed[i] if i in self.fixed else v[free.index(i)]
                          for i in scope)):
                return False
        return True

    def unit(self, edges, prefix):
        x = edges[0]
        for y, z in zip(edges[1:-1], prefix, strict=True):
            if not self.implies((x, y, z), lambda a, b, c: a+b == c):
                return False
            x = z
        return self.implies((x, edges[-1]), lambda a, b: a+b == 1)


@dataclass(frozen=True)
class Interval:
    support: tuple
    chains: tuple
    length: int

    @property
    def bounds(self):
        k = len(self.chains[0])
        return k, len(self.support)-k

    def directions(self, sign):
        """Use index -1 for the constant. Gram matrix index is index+1."""
        for i, (x, desired) in enumerate(self.support):
            vector = {x: 1} if desired == sign else {-1: 1, x: -1}
            for edges, _ in self.chains[sign]:
                vector[edges[i]] = -1
            yield vector

    @property
    def errors(self):
        # Lower, then upper. All nonzero coefficients have modulus one.
        return tuple(Fraction(sum(map(len, self.directions(s))), 2*(self.length+1)**2)
                     for s in (1, 0))


def _verified(local, support, chains, length):
    n = len(support)
    if n < 2 or len(chains) != 2 or len(chains[0]) != len(chains[1]) or 2*len(chains[0]) > n:
        return None
    if any(bit not in (0, 1) for _, bit in support):
        return None
    used = [x for x, _ in support]
    for side in chains:
        for edges, prefix in side:
            if len(edges) != n or len(prefix) != n-2:
                return None
            used.extend(edges)
            used.extend(prefix)
    if len(set(used)) != len(used) or min(used) < 0 or max(used) >= length:
        return None
    for sign, side in enumerate(chains):
        for edges, prefix in side:
            if not local.unit(edges, prefix):
                return None
        for i, (x, desired) in enumerate(support):
            column = [edges[i] for edges, _ in side]
            for e in column:
                if not local.implies((e, x), lambda v, b: not v or (b == desired) == bool(sign)):
                    return None
            for e, f in combinations(column, 2):
                if not local.implies((e, f), lambda v, w: not (v and w)):
                    return None
    proof = Interval(support, chains, length)
    return proof if max(proof.errors) < 1 else None


def verify(tables, support, chains, L):
    """Check proposed chains, including after arbitrary simultaneous renaming.

    chains[s] is a list of (n leaf labels, n-2 prefix labels) pairs.
    No placement of a token is supplied or guessed.
    """
    chains = tuple(tuple((tuple(x), tuple(u)) for x, u in side) for side in chains)
    try:
        return _verified(Local(tables), literals(support), chains, L)
    except EmptyTable:
        return None


def certify(tables, support, k, L):
    """Find the certificate in the original numbered order. A miss is inconclusive.

    For k=0 the Boolean interval is automatic, and the vectors reduce
    to the two ordinary literal directions on each coordinate.
    """
    support = tuple(sorted(literals(support)))
    n = len(support)
    if k < 0 or n < 2 or 2*k > n or any(b not in (0, 1) for _, b in support):
        return None
    if len(set(x for x, _ in support)) != n or any(not 0 <= x < L for x, _ in support):
        return None
    if k == 0:
        return Interval(support, ((), ()), L)
    try:
        local = Local(tables)
    except EmptyTable:
        return None
    stride = 2*(2*n-2)

    def chain(i):
        a = start+i*stride
        return tuple(range(a, a+2*n, 2)), tuple(range(a+2*n, a+stride, 2))

    # Filter with one prefix triple. Every label of a verified chain
    # belongs to a supplied table or is already forced by one.
    indices = {i for scope in tables for i in scope}
    for start in sorted(indices):
        if start+2*k*stride-2 >= L:
            break
        if n >= 3 and not local.implies((start, start+2, start+2*n),
                                        lambda a, b, c: a+b == c):
            continue
        if not local.unit(*chain(0)):
            continue
        chains = tuple(tuple(chain(k*s+i) for i in range(k)) for s in (0, 1))
        for order in (chains, chains[::-1]):
            proof = _verified(local, support, order, L)
            if proof is not None:
                return proof
    return None


def intersect(tables, L, ids, fields):
    """Accept field elimination objects derived on these same numbered tables.

    Return an interval and surviving integer values, or None on a miss.
    The caller is responsible for the field derivations, not for inferring
    k or converting the residues into a common orientation.
    """
    from shared_integer_from_numbered_cubic_tables import totals

    ids = tuple(ids)
    n = len(ids)
    if len(set(ids)) != n or n < 2 or not all(0 <= i < L for i in ids):
        return None
    if set(fields) != {3, 5} or any(fields[q].q != q for q in fields):
        return None
    try:
        projections = {q: space.signed(ids) for q, space in fields.items()}
    except EmptyTable:
        return None
    if any(v is None for v in projections.values()):
        return None
    signs = projections[3][0]
    if len(signs) != n or not set(signs) <= {-1, 1} or projections[5][0] != signs:
        return None
    support = tuple((x, int(s == 1)) for x, s in zip(ids, signs, strict=True))
    values = totals(n, projections)
    k = (n-13)//2 if n >= 13 and n % 2 else 0
    proof = certify(tables, support, k, L)
    if proof is None:
        return None
    lo, hi = proof.bounds
    return proof, tuple(w for w in values if lo <= w <= hi)
