"""Finite checks for the matching pinning and constant-center chart arguments."""
from itertools import combinations
from random import Random


def minimal(edges):
    out = []
    for edge in sorted(set(edges), key=int.bit_count):
        if not any(old & edge == old for old in out):
            out.append(edge)
    return out


def blocks(size, count):
    return [((1 << size)-1) << (size*i) for i in range(count)]


def pin(edges, universe, ones, keep):
    assert ones & keep == 0
    zero = universe & ~(ones | keep)
    return minimal(e & keep for e in edges if not e & zero)


def homogeneous_minor(size, cross, count=6):
    original = blocks(size, count)
    universe = (1 << (size*count))-1
    edges = minimal(original + [(a << (i*size)) | (b << (j*size))
                                  for i, j in combinations(range(count), 2)
                                  for a, b in cross])
    current = original
    counts = [0, 0]
    while True:
        assert all(block in edges for block in current)
        extra = [e for e in edges if e not in current]
        if not extra:
            assert len(current) >= count-size+2
            return counts
        sample = [e for e in extra if not (e & ~(current[0] | current[1]))]
        first_pair = [(e & current[0], e & current[1]) for e in sample]
        assert all(a and b for a, b in first_pair)
        singles = [(a, b) for a, b in first_pair if min(a.bit_count(), b.bit_count()) == 1]
        a, b = (singles or first_pair)[0]
        counts[not bool(singles)] += 1
        if b.bit_count() == 1:
            witness = b << (size*(len(current)-2))
            survive = current[:-1]
            local = a >> ((current[0] & -current[0]).bit_length()-1)
        else:
            witness = a
            survive = current[1:]
            local = b >> ((current[1] & -current[1]).bit_length()-1)
        # Coordinates are translated rather than compacted inside a block.
        first_position = (survive[0] & -survive[0]).bit_length()-1
        pool = local << first_position
        keep = sum(pool << (size*i) for i in range(len(survive)))
        reduced = pin(edges, universe, witness, keep)
        single_block = next(e for e in reduced if e & ~pool == 0)
        assert 2 <= single_block.bit_count() < current[0].bit_count()
        current = [single_block << (size*i) for i in range(len(survive))]
        edges = pin(reduced, universe, 0, sum(current))
        assert all(sum(bool(e & g) for g in current) <= 2 for e in edges)


def check_templates():
    rng = Random(3201)
    stats = [0, 0, 0, 0]
    for size in (3, 4, 5):
        shapes = [(a, b) for a in range(1, (1 << size)-1)
                  for b in range(1, (1 << size)-1)
                  if 3 <= a.bit_count() + b.bit_count() <= size]
        cases = [(x,) for x in shapes] if size <= 4 else []
        cases += [rng.sample(shapes, rng.randrange(1, min(len(shapes), 9)))
                  for _ in range(50)]
        for case in cases:
            single, mixed = homogeneous_minor(size, case)
            stats[0] += 1
            stats[1] += single
            stats[2] += mixed
            stats[3] += int(single+mixed > 1)
    return stats


def check_steiner_and_hub():
    n = 63
    triples = {(a, b, a ^ b) for a in range(1, n+1) for b in range(a+1, n+1) if a ^ b > b}
    pairs = [p for edge in triples for p in combinations(edge, 2)]
    assert len(set(pairs)) == len(pairs) == n*(n-1)//2
    selected = [(1 << j, 2 << j, 3 << j) for j in (0, 2, 4)]
    sites = set().union(*selected)
    assert {edge for edge in triples if set(edge) <= sites} == set(selected)
    for ndata in range(2, 11):
        for word in range(1 << (ndata+1)):
            original = not any(word & (1 << ndata) and word & (1 << i) and word & (1 << j)
                               for i, j in combinations(range(ndata), 2))
            expected = not (word >> ndata) or (word & ((1 << ndata)-1)).bit_count() <= 1
            assert original == expected
    return len(triples)


def check_face_rank():
    rng = Random(32703)
    checked = 0
    for n, d in [(12, 1), (16, 2)]:
        edges = [7 << (3*i) for i in range(d+1)]
        monomials = [sum(1 << i for i in indices)
                     for k in range(d+1) for indices in combinations(range(n), k)]
        for end in range(1, len(edges)+1):
            active = edges[:end]
            # A monomial in y=1+x survives the conditions exactly when it hits
            # every forbidden edge. Evaluate false, non-tail words independently.
            avoid = [m for m in monomials if any(not (m & e) for e in active)]
            pivots = {}
            for _ in range(3000):
                e = rng.choice(active)
                y = rng.randrange(1 << n) & ~e
                if d < y.bit_count() < n-d:
                    row = sum(1 << i for i, m in enumerate(avoid) if m & y == m)
                    while row and row.bit_length() in pivots:
                        row ^= pivots[row.bit_length()]
                    if row:
                        pivots[row.bit_length()] = row
                if len(pivots) == len(avoid):
                    break
            assert len(pivots) == len(avoid)
            if end > d:
                assert len(avoid) == len(monomials)
            checked += 1
    return checked


if __name__ == "__main__":
    print("homogeneous systems, singleton and larger witnesses, multiround:", check_templates())
    print("Steiner triples with complete shadow; hub controls passed:", check_steiner_and_hub())
    print("middle-slice polynomial rank tests:", check_face_rank())
