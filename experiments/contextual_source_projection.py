"""Exact anchored elliptope lift through reordered square guards."""

from itertools import combinations, combinations_with_replacement, product

from contextual_plane_relaxation import BITS3, I4, ZERO, add, nae_pair, observable, scale, square_contexts, trace


# All vectors have norm 5. Site zero is the reference, whose normalized vector is (0,1).
VECTORS = ((0, 5), (5, 0), (-3, 4), (-3, -4))
NEGATED = (False, True, False)


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def physical_operator(tag, base, coefficient):
    """80 times I ⊗ B + H_tag ⊗ C with B,C supplied at scale 16."""
    a, b = VECTORS[tag]
    reflection = (-b, a, a, b) if tag else (5, 0, 0, 5)
    assert reflection[1::2] == (a, b)  # H_tag sends the reference to v_tag
    return tuple(tuple(
        5 * (r//4 == c//4) * base[4*(r % 4) + c % 4]
        + reflection[2*(r//4) + c//4] * coefficient[4*(r % 4) + c % 4]
        for c in range(8)) for r in range(8))


def multiply(left, right):
    cols = tuple(zip(*right))
    return tuple(tuple(dot(row, col) for col in cols) for row in left)


def contextual_rows(tag, source_bit, square_word, forbidden):
    g1, g2, g3 = (x ^ y for x, y in zip(square_word, forbidden))
    # The three identical prefix helpers ignore the source and equal 1-g1.
    row = (g1, source_bit ^ NEGATED[tag-1], 1-g1) if tag else (g1, g2, g3)
    return nae_pair(row, int(not any(row[:2])))


def affine_product(left, right, pure=False):
    i, b, c = left
    j, d, e = right
    if pure:
        b, c, d, e = (matrix[::4] for matrix in (b, c, d, e))
    return (25 * dot(b, d) + dot(VECTORS[0], VECTORS[i]) * dot(c, d)
            + dot(VECTORS[0], VECTORS[j]) * dot(b, e) + dot(VECTORS[i], VECTORS[j]) * dot(c, e))


def main():
    # Pair correlations of three classical signs sum to at least -1 on each word.
    assert sum(dot(a, b) for a, b in combinations(VECTORS[1:], 2)) == -37 < -25
    assert [dot(VECTORS[0], v) for v in VECTORS[1:]] == [0, 20, -20]
    identity = tuple(tuple(int(r == c) for c in range(8)) for r in range(8))
    operators = {}
    tested = spectral_rows = 0
    for _, parity, _, projectors in square_contexts():
        for forbidden in BITS3:
            if sum(forbidden) % 2 == parity:
                continue
            for tag, part in product(range(4), range(2)):
                rows = [[contextual_rows(tag, bit, word, forbidden)[part] for word in BITS3]
                        for bit in (0, 1)]
                for bit_rows in rows:
                    for signs, projector in zip(bit_rows, projectors):
                        if trace(projector):
                            assert len(set(signs)) == 2
                            spectral_rows += 1
                local = []
                for site in range(3):
                    plus, minus = [observable(projectors, [row[site] for row in bit_rows])
                                   for bit_rows in rows]
                    key = (tag, add(plus, minus), add(plus, scale(-1, minus)))
                    if key not in operators:
                        operators[key] = physical_operator(*key)
                    local.append(operators[key])
                pairs = []
                for a, b in combinations(local, 2):
                    ab = multiply(a, b)
                    assert ab == multiply(b, a)
                    pairs.append(ab)
                # Four times the monochromatic projection is I + AB + BC + CA.
                assert all(sum(ab[i][j] for ab in pairs) == -80**2 * identity[i][j]
                           for i, j in product(range(8), repeat=2))
                tested += 1

    keys = list(operators)
    images = {}
    pure_images = {}
    for key, matrix in operators.items():
        assert matrix == tuple(zip(*matrix))
        assert multiply(matrix, matrix) == tuple(tuple(80**2*x for x in row) for row in identity)
        # Source input is the reference basis vector, square input is normalized trace.
        images[key] = tuple(row[c] for row in matrix for c in range(4, 8))
        pure_images[key] = tuple(row[4] for row in matrix)
    for left, right in combinations_with_replacement(keys, 2):
        assert affine_product(left, right) == dot(images[left], images[right])
        assert affine_product(left, right, pure=True) == dot(pure_images[left], pure_images[right])
    # Check that the exact affine map retains the full *anchored* source Gram.
    anchor = (0, scale(16, I4), ZERO)
    sources = [anchor] + [(i, ZERO, scale(16, I4)) for i in range(1, 4)]
    for i, j in product(range(4), repeat=2):
        assert affine_product(sources[i], sources[j]) == 4 * 16**2 * dot(VECTORS[i], VECTORS[j])
        assert affine_product(sources[i], sources[j], pure=True) == 16**2 * dot(VECTORS[i], VECTORS[j])
    print(f"{tested} commuting NAE triples, {spectral_rows} satisfying spectral rows, "
          f"{len(keys)*(len(keys)+1)//2} affine Gram entries and 16 anchored source entries per state passed")


if __name__ == "__main__":
    main()
