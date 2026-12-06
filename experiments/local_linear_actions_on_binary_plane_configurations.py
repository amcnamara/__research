"""Certify a common binary doubling, or one missing local linear action."""

from dataclasses import dataclass


def support(word):
    while word:
        low = word & -word
        yield low.bit_length() - 1
        word ^= low


def parity(x):
    return x.bit_count() & 1


def dependencies(vectors):
    """Fundamental dependencies, with their complete index sets."""
    pivots = {}
    for i, x in enumerate(vectors):
        tag = 1 << i
        while x:
            p = x.bit_length() - 1
            if p not in pivots:
                pivots[p] = x, tag
                break
            a, b = pivots[p]
            x ^= a
            tag ^= b
        if not x:
            yield tag


def action_equations(planes):
    images = [v for plane in planes for v in plane[:2]]
    equations = []
    for dep in dependencies(images):
        rows = {}
        for i in support(dep):
            for j, ray in enumerate(planes[i//2][:2]):
                for bit in support(ray):
                    rows[bit] = rows.get(bit, 0) ^ (1 << (2*i+j))
        equations.extend(v for v in rows.values() if v)
    return tuple(dict.fromkeys(equations))


def kernel(equations, width):
    directions = [1 << j for j in range(width)]
    for row in equations:
        pivot = next((v for v in directions if parity(v & row)), 0)
        if pivot:
            directions = [v ^ pivot if parity(v & row) else v for v in directions if v != pivot]
    return directions


def sum_selected(rows, selector):
    result = 0
    for j in support(selector):
        result ^= rows[j]
    return result


def local_table(table, value):
    a, b = table & 3, table >> 2
    return (0, a, b, a ^ b)[value]


def fit(equations):
    """Find a parameter vector for the prescribed local matrix entries."""
    pivots = {}
    for row, bit in equations:
        while row:
            p = row.bit_length()-1
            if p not in pivots:
                pivots[p] = row, bit
                break
            r, b = pivots[p]
            row ^= r
            bit ^= b
        if not row and bit:
            raise ValueError("incompatible requested local matrices")
    solution = 0
    for p, (r, b) in sorted(pivots.items()):
        if parity(r & solution) != b:
            solution |= 1 << p
    return solution


@dataclass(frozen=True)
class MissingAction:
    plane: int
    local_parity: int
    defining_rows: tuple


@dataclass(frozen=True)
class Projector:
    images: tuple
    kernels: int
    endomorphism_dimension: int


def certify(holes):
    planes = tuple(sorted(set(tuple(sorted(p)) for p in holes)))
    if not planes or any(len(p) != 3 or p[0] <= 0 or p[0] ^ p[1] != p[2] for p in planes):
        raise ValueError("expected nonzero binary two-planes")
    rows = action_equations(planes)
    basis = kernel(rows, 4*len(planes))
    representatives = {}
    for j in range(len(planes)):
        restrictions = [(v >> (4*j)) & 15 for v in basis]
        for mask in range(1,16):
            if not any(parity(v & mask) for v in restrictions):
                target = mask << (4*j)
                # Return parity premises that XOR to this missing local action.
                dep = next(d for d in dependencies((*rows, target)) if d >> len(rows))
                summands = tuple(rows[i] for i in support(dep ^ (1 << len(rows))))
                assert sum_selected(summands, (1 << len(summands))-1) == target
                return MissingAction(j, mask, summands)
        functionals = tuple(sum(((v >> bit) & 1) << i for i,v in enumerate(restrictions))
                            for bit in range(4))
        signature = frozenset(sum_selected(functionals, mask) for mask in range(16))
        representatives.setdefault(signature, functionals)

    def prescribe(table):
        constraints = [(v, (table >> b) & 1) for forms in representatives.values()
                       for b,v in enumerate(forms)]
        return sum_selected(basis, fit(constraints))

    projection, swap = prescribe(1), prescribe(6)
    images = []
    for j, plane in enumerate(planes):
        p, s = (v >> (4*j) & 15 for v in (projection, swap))
        assert p not in (0,9)
        for x in (1,2):
            assert local_table(p, local_table(p,x)) == local_table(p,x)
            assert local_table(s, local_table(s,x)) == x
            assert local_table(s, local_table(p, local_table(s,x))) == x ^ local_table(p,x)
        ray = local_table(p,1) or local_table(p,2)
        other = local_table(s,ray)
        assert ray != other and other
        images.append((plane[ray-1], plane[other-1]))
    return Projector(tuple(images), len(representatives), len(basis))
