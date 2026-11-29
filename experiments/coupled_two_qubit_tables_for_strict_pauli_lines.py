"""Construct a scalar SAT word by pairing supplied two-qubit factors on genuine strict lines."""

from fractions import Fraction as F
from functools import lru_cache
from itertools import permutations, product

from rounding_named_pauli_clause_measurements import lift_frame, lines, multiply, ordinary_loss, symplectic
from rounding_products_of_contextual_pauli_lines import minimize_wrong_corners


PAIR_WORD = 0x1d60764c313d9288024f0f9a4b7f126558063cd65aa3b9e3ab33acebb
PAIR_BIAS = F(343, 675)
SINGLE_BIAS = F(3, 5)


def pair_bit(a, b):
    return (PAIR_WORD >> (15*(a-1) + b-1)) & 1


@lru_cache(None)
def layer_tables():
    triples = sorted(p for a, b, c, _ in lines(2) for p in permutations((a, b, c)))
    index = {p: i for i, p in enumerate(triples)}
    signs = [(-1)**(multiply(a, b, 2)//2) for a, b, _ in triples]
    pair = [[signs[i]*signs[j]*(-1)**sum(pair_bit(a, b) for a, b in zip(x, y))
             for j, y in enumerate(triples)] for i, x in enumerate(triples)]
    first = list(map(sum, pair))
    assert F(sum(first), 90**2) == PAIR_BIAS and F(sum(signs), 90) == SINGLE_BIAS
    frames = []
    for x, z in product(range(1, 16), repeat=2):
        if not symplectic(x, z, 2):
            continue
        rest = [a for a in range(1, 16) if not (symplectic(a, x, 2) or symplectic(a, z, 2))]
        for u, v in product(rest, repeat=2):
            if symplectic(u, v, 2):
                images = [lift_frame(a, 2, ((x, u), (z, v))) for a in range(16)]
                lines_image = [index[tuple(images[a][0] for a in t)] for t in triples]
                frames.append((images, lines_image))
    return index, signs, pair, first, frames


def coupled_bit(digits):
    return sum(pair_bit(a, b) for a, b in zip(digits[::2], digits[1::2])) % 2


def round_strict_lines(clauses, table):
    """Fix two frames per pair by conditional expectation, and fix one common binary character."""
    if not table or not clauses:
        raise ValueError("expected a nonempty set of named strict Pauli lines")
    r = len(next(iter(table.values()))[0])
    if not r or any(len(digits) != r or any(a not in range(1, 16) for a in digits)
                    or s not in (0, 1) for digits, s in table.values()):
        raise ValueError("expected positive two-qubit directions and a sign at every name")
    index, signs, pair, first, frames = layer_tables()
    patterns = []
    for row in clauses:
        if len(row) != 3 or len({abs(v) for v in row}) != 3:
            raise ValueError("expected proper ternary rows")
        triples = tuple(zip(*(table[abs(v)][0] for v in row)))
        if any(t not in index for t in triples):
            raise ValueError("expected a strict line in every factor")
        labels = [index[t] for t in triples]
        product_sign = (-1)**sum(table[abs(v)][1] + (v < 0) for v in row)
        for h in labels:
            product_sign *= signs[h]
        if product_sign != -1:
            raise ValueError("the supplied operators do not have odd signed product")
        patterns.append(labels)
    selected = []
    weights = [1]*len(patterns)
    for j in range(0, r, 2):
        paired = j+1 < r
        weights_by_line = [0]*90
        for w, row in zip(weights, patterns):
            weights_by_line[row[j]] += w
        price = first if paired else signs
        f = max(frames, key=lambda frame: sum(w*price[t] for w, t in zip(weights_by_line, frame[1])))
        selected.append(f[0])
        left = [f[1][row[j]] for row in patterns]
        if paired:
            joint = {}
            for w, a, row in zip(weights, left, patterns):
                key = (a, row[j+1])
                joint[key] = joint.get(key, 0) + w
            g = max(frames, key=lambda frame: sum(w*pair[a][frame[1][b]] for (a, b), w in joint.items()))
            selected.append(g[0])
            for i, row in enumerate(patterns):
                weights[i] *= pair[left[i]][g[1][row[j+1]]]
        else:
            weights = [w*signs[a] for w, a in zip(weights, left)]
    start = PAIR_BIAS**(r//2) * SINGLE_BIAS**(r%2)
    if sum(weights) < len(clauses)*start:
        raise ArithmeticError("the fixed frames fell below their conditional average")
    values = {}
    directions = {}
    for name, (digits, s) in table.items():
        moved = [frame[a] for frame, a in zip(selected, digits)]
        values[name] = (s + sum(bit for _, bit in moved) + coupled_bit([a for a, _ in moved])) % 2
        directions[name] = sum(a << (4*j) for j, a in enumerate(digits))
    word = minimize_wrong_corners(clauses, values, directions)
    price = len(clauses)*(1-start)/8
    if ordinary_loss(clauses, word) > price:
        raise ArithmeticError("the emitted word exceeds the certified clause loss")
    return word, price
