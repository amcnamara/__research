"""Check both clause projections and the nonnegative converse on literal native rows."""

from itertools import product
from math import prod

from check_sat_loss_at_five_row_junctions import BITS, TRIPLES, literal_masks, loss, print_native


def packed(bits):
    return sum(bit << i for i, bit in enumerate(bits))


def pinned_extensions():
    rows_checked = 0
    for decorated in (False, True):
        stride = 5 + 2*decorated
        for negations in TRIPLES:
            clause = tuple((-1 if neg else 1)*i for i, neg in enumerate(negations, 1))
            _, last, blocks = print_native([clause], decorated)
            masks = literal_masks(blocks[0])
            for raw in TRIPLES:
                u, v, w = (bit ^ neg for bit, neg in zip(raw, negations))
                for odd in (False, True):
                    path = (u, 1-w if odd else u | v, 1)
                    triangles = (1, 1-u, 0)
                    bits = [*raw, 0]
                    for vertex, triangle in zip(path, triangles):
                        bits.extend((vertex, 1, 1))
                        if decorated:
                            bits.append(triangle)
                    bits.append(0)
                    assert len(bits) == last
                    word = packed(bits)
                    failures = [i for i, row in enumerate(masks) if loss([row], word)]
                    expected = []
                    if odd and not v and u == w:
                        # The two middle endpoint rows fail on 000 and 101 respectively.
                        expected = [stride + u]
                    if not odd and not (u or v or w):
                        expected = [2*stride]
                    assert failures == expected
                    rows_checked += len(masks)
    return rows_checked


def port_and_closing_factors():
    port_entries = closing_entries = 0
    for decorated in (False, True):
        stride = 5 + 2*decorated
        for negations in TRIPLES:
            clause = tuple((-1 if neg else 1)*i for i, neg in enumerate(negations, 1))
            anchor, pad, blocks = print_native([clause], decorated)
            masks = literal_masks(blocks[0])
            previous = anchor
            for i, neg in enumerate(negations):
                vertex = anchor + 1 + i*(3+decorated)
                port = masks[stride*i:stride*(i+1)]
                for p, q, truth, right, helper in product(BITS, repeat=5):
                    for triangle in BITS if decorated else (0,):
                        named = [(previous, p), (vertex, q), (i+1, truth ^ neg),
                                 (vertex+1, right), (vertex+2, helper)]
                        if decorated:
                            named.append((vertex+3, triangle))
                        word = sum(bit << (name-1) for name, bit in named)
                        difference = p ^ q
                        actual = [loss([row], word) for row in port]
                        assert sum(actual[:2]) == difference*(1-truth)
                        assert sum(actual[2:4]) == difference*(1-right)
                        assert actual[4] == (1-truth)*(1-right)*(1-helper)
                        if decorated:
                            assert sum(actual[5:]) == int(p == q == triangle)
                        port_entries += 1
                previous = vertex
            for a, q, pad_bit in product(BITS, repeat=3):
                word = (a << (anchor-1)) | (q << (previous-1)) | (pad_bit << (pad-1))
                assert loss(masks[3*stride:], word) == int(a == q)
                closing_entries += 1
    return port_entries, closing_entries


def triangle_defect(a, b, c):
    value = (a ^ b) + (b ^ c) - (a ^ c)
    assert value == 2*((1-a)*b*(1-c) + a*(1-b)*c)
    assert value == 2*((a-b)*(c-b))**2
    return value


def converse():
    checked = 0
    for truth in TRIPLES:
        failure = prod(1-u for u in truth)
        for path in product(BITS, repeat=4):
            a, v1, v2, v3 = path
            differences = [p ^ q for p, q in zip(path, path[1:])]
            closing = int(a == v3)
            endpoint = sum(d*(1-u) for d, u in zip(differences, truth))
            terms = [(1-failure)*closing]
            terms.extend(d*((1-u)-failure) for d, u in zip(differences, truth))
            terms.extend((failure*triangle_defect(a, v1, v2),
                          failure*triangle_defect(a, v2, v3)))
            assert min(terms) >= 0 and sum(terms) == closing + endpoint - failure
            b1, b2, q = (1-u for u in truth)
            p = b1*b2
            roots = ((b1-p)*(a-v1), (b2-p)*(v1-v2), p*(a-v1)*(v2-v1),
                     (1-q)*(1-a-v3), q*(v2-v3)*(1-a-v3),
                     (a-v2)*p*(1-q), (1-a-v2)*q*(1-p))
            squares = sum(c*r*r for c, r in zip((1, 1, 2, 1, 2, 1, 1), roots))
            assert squares == closing + endpoint - failure
            checked += 1
    return checked


def all_literal_limits():
    # An arbitrary private completion can only add to these endpoint and closing losses.
    inputs = TRIPLES[1:]
    literals = [(bit,)*len(inputs) for bit in BITS]
    literals += [tuple(raw[j] ^ neg for raw in inputs) for j in range(3) for neg in BITS]
    maxima = []
    for anchor in BITS:
        best = 0
        for path_map in product(literals, repeat=3):
            passing = 0
            for truth, vertices in zip(inputs, zip(*path_map)):
                path = (anchor, *vertices)
                passing += int(anchor != path[3] and
                               all(u or p == q for u, p, q in zip(truth, path, path[1:])))
            best = max(best, passing)
        maxima.append(best)
    assert maxima == [6, 6]
    return len(BITS)*len(literals)**3, maxima


def affine_minimax():
    # The lower bound sums the losses at these four distinct satisfying inputs.
    four = ((1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 0, 1))
    for v1, v2, v3 in TRIPLES:
        path = (0, v1, v2, v3)
        lower = (1-v1, v1+1-v2, v2, v1-v2)
        for truth, bound in zip(four, lower):
            paid = (1-v3) + sum((a ^ b)*(1-u) for u, a, b in zip(truth, path, path[1:]))
            assert paid >= bound
    for left, right in ((four[0], (0, 1, 1)), (four[2], (1, 1, 0))):
        # Both sides have total coefficient one, so this also tests the affine identity.
        assert tuple(a + b - c for a, b, c in zip(left, right, four[1])) == four[3]

    scores = 0
    for decorated, signs, anchor in product(BITS, TRIPLES, BITS):
        clause = tuple((-1 if neg else 1)*i for i, neg in enumerate(signs, 1))
        _, _, blocks = print_native([clause], decorated)
        rows = literal_masks(blocks[0])
        for truth in TRIPLES:
            u, _, w = truth
            total = 0
            for p, q in ((u, 1-w), (1-w, 1-w), (0, 1-w), (u, 1)):
                bits = [*(x ^ sign for x, sign in zip(truth, signs)), anchor]
                for vertex, y in zip((p, q, 1), (1, 1-p, 0)):
                    bits.extend((vertex ^ anchor, 1, 1))
                    if decorated:
                        bits.append(y ^ anchor)
                bits.append(0)
                total += loss(rows, packed(bits))
                scores += 1
            assert total == (4 if not any(truth) else int(truth in four))
    return scores


if __name__ == '__main__':
    print('Printed rows on both extensions at all signed inputs', pinned_extensions())
    print('Exhaustive free port and closing tables', port_and_closing_factors())
    print('Complete source/path nonnegative identities', converse())
    print('Literal path maps and maximal coverage of seven satisfying corners', all_literal_limits())
    print('Full native scores for the sharp affine-mean mixture', affine_minimax())
