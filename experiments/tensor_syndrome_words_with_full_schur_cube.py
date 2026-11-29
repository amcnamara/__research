"""Full words for two supplied tensor families and local repairs without factor labels."""

from itertools import combinations, product

import numpy as np

from full_support_on_regular_column_directions import echelon, syndrome


PRIME_COLUMNS = [
    (1,703,721,567), (1,425,307,591), (1,75,133,100), (1,175,994,878),
    (1,860,427,434), (1,215,890,813), (1,881,137,716), (1,795,181,731),
    (1,649,303,367), (1,114,294,380), (1,675,532,624), (1,331,81,826),
    (1,686,104,224), (1,971,796,99),
]
TERNARY_INDICES = (
    1,34,52,53,56,70,80,83,89,93,98,99,105,108,114,121,124,135,142,147,149,
    150,151,153,166,169,174,179,195,218,227,237,246,258,260,268,271,280,281,
    282,291,292,293,294,297,305,306,309,313,325,331,334,335,336,353,361,
)


def projective(dimension):
    return [(0,)*j + (1,) + tail for j in range(dimension)
            for tail in product(range(3), repeat=dimension-j-1)]


def ternary_columns():
    points = projective(6)
    return [points[i] for i in TERNARY_INDICES]


def particular(columns, target, prime):
    rows = [[column[i] for column in columns] + [a] for i,a in enumerate(target)]
    rows, pivots = echelon(rows, len(columns), prime)
    if any(row[-1] for row in rows[len(pivots):]):
        return None
    word = [0] * len(columns)
    for row,j in zip(rows,pivots):
        word[j] = row[-1]
    return word


def circuit_word(columns, target, prime, limit=5):
    """Preserve the supplied syndrome and repair a zero via a short kernel vector."""
    word = particular(columns, target, prime)
    if word is None:
        return None
    for i in range(len(columns)):
        if word[i]:
            continue
        others = [k for k in range(len(columns)) if k != i]
        found = False
        for rest in combinations(others, min(limit-1, len(others))):
            local = particular([columns[k] for k in rest], columns[i], prime)
            if local is None:
                continue
            coeff = [1] + [-a % prime for a in local]
            sites = (i,) + rest
            avoid = {-word[k]*pow(a,-1,prime) % prime for k,a in zip(sites, coeff) if a}
            t = next((t for t in range(len(avoid)+1) if t < prime and t not in avoid), None)
            if t is None:
                continue
            for k,a in zip(sites, coeff):
                word[k] = (word[k]+t*a) % prime
            found = True
            break
        if not found:
            return None
    return tuple(word)


def normalize(v):
    scale = next((int(x) for x in v if x), 0)
    return tuple(int(x)*scale % 3 for x in v) if scale else None


def ternary_blocks(columns):
    """Find six-site rank-three blocks from the actual, possibly relabeled matrix."""
    index = {normalize(v):i for i,v in enumerate(columns)}
    assert len(index) == len(columns) and None not in index
    covered, blocks = set(), []
    vectors = projective(3)
    for i in range(len(columns)):
        if i in covered:
            continue
        others = [j for j in range(len(columns)) if i != j]
        for j,k in combinations(others,2):
            locations = []
            for x,y,z in vectors:
                column = normalize([(x*a+y*b+z*c) % 3
                                    for a,b,c in zip(columns[i],columns[j],columns[k])])
                if column is None:
                    break
                if column in index:
                    locations.append(index[column])
            else:
                for block in combinations(locations,6):
                    if i not in block:
                        continue
                    small = [columns[l] for l in block]
                    table = {syndrome(small, w, len(columns[i]), 3):w
                             for w in product((1,2), repeat=6)}
                    if len(table) == 27:
                        blocks.append((block,table))
                        covered.update(block)
                        break
                if i in covered:
                    break
    return blocks, covered


def ternary_word(columns, target, blocks):
    covered = sorted({i for block, _ in blocks for i in block})
    word = [1]*len(columns)
    for i in covered:
        word[i] = 0
    offset = syndrome(columns,word,len(target),3)
    residual = [(a-b) % 3 for a,b in zip(target,offset)]
    solved = particular([columns[i] for i in covered], residual, 3)
    if solved is None:
        return None
    for i,value in zip(covered,solved):
        word[i] = value
    for block, table in blocks:
        partial = syndrome([columns[i] for i in block], [word[i] for i in block], len(target), 3)
        for i,value in zip(block, table[partial]):
            word[i] = value
    return tuple(word) if all(word) else None


def base_inverse(columns, prime):
    """Precompute a base right inverse used independently on each tensor axis."""
    r = len(columns[0])
    if prime == 3:
        blocks, covered = ternary_blocks(columns)
        assert len(covered) == len(columns)
        lookup = {t: ternary_word(columns, t, blocks) for t in product(range(3), repeat=r)}
        return lambda target: lookup[tuple(target)]
    kernel = circuit_word(columns, (0,)*r, prime)
    assert kernel and all(kernel)
    units = [tuple(int(i == j) for i in range(r)) for j in range(r)]
    sections = np.array([particular(columns, u, prime) for u in units], dtype=np.int64)
    shifts = np.array(kernel, dtype=np.int64)

    def find(target):
        point = np.array(target) @ sections % prime
        for t in range(len(columns)+1):
            answer = (point + t*shifts) % prime
            if np.all(answer):
                return answer
        raise AssertionError("more forbidden parameters than base coordinates")

    return find


def map_axis(array, axis, operation):
    first = np.moveaxis(array, axis, 0)
    matrix = first.reshape(first.shape[0], -1)
    result = operation(matrix)
    shape = (result.shape[0],) + first.shape[1:]
    return np.moveaxis(result.reshape(shape), 0, axis)


def tensor_word(columns, prime, target, forbidden, inverse):
    base = np.array(columns, dtype=np.int64).T
    shifted = np.array(forbidden, dtype=np.int64)
    for axis in range(target.ndim):
        shifted = map_axis(shifted, axis, lambda matrix: base @ matrix % prime)
    word = (target-shifted) % prime
    for axis in range(target.ndim):
        word = map_axis(word, axis, lambda matrix: np.array([inverse(t) for t in matrix.T]).T)
    return (word+forbidden) % prime
