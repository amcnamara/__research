"""Price complete seven-point restrictions created by finite-rank conditioning."""

from itertools import combinations

from readout_frontier import basis_insert
from rounding_graphic_whole_star_comparisons_after_parity_pins import standard_columns


def subspace_bases(n, k):
    for pivots in combinations(range(n), k):
        free = [(i, j) for i, p in enumerate(pivots) for j in range(p) if j not in pivots]
        for mask in range(1 << len(free)):
            basis = [1 << p for p in pivots]
            for bit, (i, j) in enumerate(free):
                if mask & (1 << bit):
                    basis[i] |= 1 << j
            yield basis


def quotient(vector, basis):
    for row in reversed(basis):
        if vector & (1 << (row.bit_length()-1)):
            vector ^= row
    return vector


def every_pin_space():
    free = [1 << i for i in range(7)]
    found = total = 0
    for k in range(8):
        for basis in subspace_bases(7, k):
            projected = {quotient(v, basis) for v in free}
            plane = len(projected) == 7 and 0 not in projected and all(
                a == b or a ^ b in projected for a, b in combinations(projected, 2))
            assert not plane or k == 4
            found += plane
            total += 1
    assert found == 30
    return total, found


def relation_basis(plane, index):
    # In the space of original occurrences, lift four independent Fano cycles.
    echelon = {}
    relations = []
    for a, b, c in combinations(plane, 3):
        if a ^ b ^ c == 0:
            mask = (1 << index[a]) | (1 << index[b]) | (1 << index[c])
            if basis_insert(echelon, mask):
                relations.append(mask)
    assert len(relations) == 4
    return relations


def adaptive_families():
    tests = 0
    for k in range(1, 25):
        for form in ("separate", "book", "chain"):
            planes = []
            for i in range(k):
                if form == "separate":
                    a, b, c = [1 << (3*i+j) for j in range(3)]
                else:
                    a = 1 if not i or form == "book" else planes[-1][-1]
                    b, c = 1 << (2*i+1), 1 << (2*i+2)
                planes.append((a,b,c,a^b,b^c,c^a,a^b^c))
            points = sorted(set().union(*map(set, planes)))
            index = {v: j for j, v in enumerate(points)}
            # Independent source occurrences. Their images are the projected labels.
            nullity = len(points)-standard_columns(points)[1]
            assert nullity == 4*k
            assert len(points) == (7*k if form == "separate" else 6*k+1)
            for order in (planes, planes[::-1]):
                remaining = set(points)
                relations = []
                for j, plane in enumerate(order):
                    future = set().union(*map(set, order[j+1:]))
                    assert set(plane) <= remaining and len(set(plane) & future) <= 1
                    relations.extend(relation_basis(plane, index))
                    remaining.difference_update(set(plane)-future)
                assert standard_columns(relations)[1] == 4*k
                for mask in relations:
                    image = 0
                    for j, v in enumerate(points):
                        if mask & (1 << j):
                            image ^= v
                    assert image == 0
                tests += len(relations)
    return tests


def projection_with_a_long_circuit():
    # Every single-column deletion from the sole circuit restores independence.
    counts = []
    for size in range(3, 22):
        orig = [1 << i for i in range(size-1)]+[(1 << (size-1))-1]
        assert standard_columns(orig)[1] == size-1
        for drop in range(size):
            assert standard_columns(orig[:drop]+orig[drop+1:])[1] == size-1
        counts.append(size)
    # At radius 6 the joint four-relation lower bound can first lose one dimension.
    # Replace the seventh free column by the sum of the first six. Their target
    # Fano images also sum to zero, so the quotient now costs exactly three pins.
    source = [1 << i for i in range(6)] + [63]
    fano_rows = relation_basis(tuple(range(1,8)), {v: v-1 for v in range(1,8)})
    witnesses = []
    for mask in fano_rows:
        syndrome = 0
        for i, col in enumerate(source):
            if mask & (1 << i):
                syndrome ^= col
        witnesses.append(syndrome)
    assert standard_columns(witnesses)[1] == 3
    return sum(counts), len(witnesses)


def absorbed_occurrence_controls():
    checks = 0
    for k in range(1, 12):
        points = [a << (3*j) for j in range(k) for a in range(1, 8)]
        index = {a: i for i, a in enumerate(points)}
        base = [z for j in range(k) for z in relation_basis(points[7*j:7*j+7], index)]
        for repeats in range(1, 8):
            for zeros in range(4):
                labels = points*repeats+[0]*zeros
                relations = list(base)
                for i in range(len(points), len(labels)):
                    a = labels[i]
                    relations.append((1 << i) ^ ((1 << index[a]) if a else 0))
                assert all(z.bit_count() <= 3 for z in relations)
                assert standard_columns(relations)[1] == len(relations)
                assert len(relations) == len(labels)-3*k
                assert 7*len(relations) >= 4*len(labels)
                checks += 1
    return checks


if __name__ == "__main__":
    print("All pin subspaces of seven free columns and full Fano quotients", every_pin_space())
    print("Independent relation lifts in both elimination orders", adaptive_families())
    print("Circuit deletions and the radius-six exception", projection_with_a_long_circuit())
    print("Multiplicity and zero-label rank comparisons", absorbed_occurrence_controls())
