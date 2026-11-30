"""A girth-six signed socket cover with full-block coherence and many false sibling directions."""

from collections import Counter
from random import Random


def rank(rows, width):
    pivots = [0] * width
    dimension = 0
    for mask in rows:
        while mask:
            j = mask.bit_length() - 1
            if not pivots[j]:
                pivots[j] = mask
                dimension += 1
                break
            mask ^= pivots[j]
    return dimension


def old_layout():
    q, degree, types = 127, 124, 60
    positives = [(x, y) for x in range(degree//2) for y in range(q)]
    negatives = [(x, y) for x in range(degree//2, degree) for y in range(q)]
    rng = Random(52108)
    rng.shuffle(positives)
    rng.shuffle(negatives)
    # Two distinct lines meet at most once, so the unsigned incidence graph has no square.
    for dx in range(q):
        for dy in range(q):
            if dx or dy:
                assert sum((dx*v + dy) % q == 0 for v in range(types)) <= 1
    layers = positives + negatives
    names = [tuple(v*q + (y+x*v) % q for v in range(types)) for x, y in layers]
    for half in (names[:len(positives)], names[len(positives):]):
        counts = Counter(name for star in half for name in star)
        assert len(counts) == types*q and set(counts.values()) == {degree//2}
    return names, len(positives), types*q


def sheet_atoms():
    old, length, width = old_layout()
    types = 60
    original = [sum(1 << v for v in row) for row in old]
    old_pair_dim = width - rank((a ^ b for a, b in zip(original[::2], original[1::2])), width)
    assert old_pair_dim == types
    # Reserve the first old pair. Assign one of the next sixty pairs to each type.
    twist = {2*(v+1)+side:v for v in range(types) for side in (0, 1)}
    new = []
    changes = 0
    slots = [Counter(), Counter()]
    row_costs = [0, 0]
    rng = Random(55129)
    word = [rng.randrange(2) for _ in range(2*width)]
    for j, row in enumerate(old):
        for sheet in (0, 1):
            indices = [2*name + (sheet ^ (twist.get(j) == v)) for v, name in enumerate(row)]
            assert len(set(indices)) == types
            slots[j >= length].update(indices)
            mask = sum(1 << v for v in indices)
            new.append(mask)
            changes += sum(a != 2*b + sheet for a, b in zip(indices, row))
            # Optimize the fresh pivot in each of the two versions on the very same exterior.
            for which, targets in enumerate((indices, [2*name + sheet for name in row])):
                critical = [not (word[a] ^ (j >= length)) and not (word[b] ^ (j >= length))
                            for a,b in zip(targets[::2], targets[1::2])]
                row_costs[which] += min(sum(critical[:15]), sum(critical[15:]))
    assert changes == 4*types and abs(row_costs[0]-row_costs[1]) <= changes
    for side in slots:
        assert len(side) == 2*width and set(side.values()) == {62}
    block = 2 * length
    full_dim = 2*width - rank((row ^ new[(i//block)*block] for i,row in enumerate(new)), 2*width)
    assert full_dim == types
    # Rows of the new sibling matrix are old masks replicated on both sheet columns.
    # Hence rank equals rank(old); sheet twists disappear exactly.
    interleaved = [(new[i] ^ new[i+1]) for i in range(0,len(new),2)]
    for mask, row in zip(interleaved, old):
        assert mask == sum(3 << (2*site) for site in row)
    new_pair_dim = 2*width - rank(original, width)
    assert new_pair_dim >= width and new_pair_dim > full_dim
    return len(old), len(new), 2*width, old_pair_dim, full_dim, new_pair_dim, changes, row_costs


if __name__ == "__main__":
    print("Old/new pivots, new clones, three nullities, switched ordinary-row bound, word costs",
          sheet_atoms(), flush=True)
