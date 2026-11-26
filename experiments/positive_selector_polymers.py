"""Check positive bridge expansions, host components, and the phase mixture by exact transfer."""

from fractions import Fraction
from itertools import product
from math import prod

from interior_selector_marginal import W, bridge, mul, private, trace_chain


ONES = [[1]*3 for _ in range(3)]


def local_tables(bits, free):
    a, b = bits
    x_table = [private(a or not x) for x in ((0, 1) if free else (1,))]
    work = [[sum(mat[i][j] for mat in x_table) for j in range(3)] for i in range(3)]
    return [private(not a or b), private(a or not b), work, private(b, True)]


def components(chosen, footprint):
    todo = set(chosen)
    result = []
    while todo:
        group = {todo.pop()}
        frontier = list(group)
        while frontier:
            v = frontier.pop()
            new = {w for w in todo if footprint[v] & footprint[w]}
            todo -= new
            group |= new
            frontier.extend(new)
        result.append(group)
    return result


def run(free):
    k = 2
    kappa = Fraction(3, W**k-1)
    host = [{0, 1, 2}, {0, 1, 3}] + [{j, (j+1) % 4} for j in range(4)]
    checked = split = 0
    mixture = [Fraction(0)]*4
    actual = []
    canonical = []
    for bits in product(range(2), repeat=2):
        pairs = local_tables(bits, free)
        actual.append(Fraction(trace_chain([mul(mat, bridge(k, int(j == 3)))
                                            for j, mat in enumerate(pairs)]), (W**k-1)**4))
        canonical.append(int(sum(bits) > 1))
    for b in range(2):
        homogeneous = prod(sum(map(sum, mat)) for mat in local_tables((b, b), free))
        def weight(objects):
            bits = tuple(b ^ (i in objects) for i in range(2))
            tables = local_tables(bits, free)
            factors = []
            nopen = 0
            for j, table in enumerate(tables):
                connection = ONES
                if j+2 in objects:
                    connection = [[int((i-h-int(j == 3)) % 3 == 0)
                                   for h in range(3)] for i in range(3)]
                    nopen += 1
                factors.append(mul(table, connection))
            return Fraction(trace_chain(factors), homogeneous)*kappa**nopen
        for mask in range(64):
            objects = {i for i in range(6) if mask >> i & 1}
            parts = components(objects, host)
            w = weight(objects)
            assert w == prod(weight(part) for part in parts)
            checked += 1
            split += len(parts) >= 2
            bits = tuple(b ^ (i in objects) for i in range(2))
            idx = 2*bits[0]+bits[1]
            if b == canonical[idx]:
                mixture[idx] += homogeneous*w
    assert actual == mixture
    return checked, split, len(actual)


if __name__ == '__main__':
    rows = [run(False), run(True)]
    total, split, masses = map(sum, zip(*rows))
    print(f"{total} exact bridge/defect weights, {split} with multiple host components; "
          f"{masses} full phase-mixture masses with fixed and free source boundaries.")
