"""Exact shell, cyclic-line and overwrite controls for the full Latin SAT filler."""

from collections import Counter
from itertools import product


PATTERNS = (1, 2, 4, 6, 5, 3)
OFFSETS = ((1, 0), (-1, 0), (0, 1), (0, -1), (1, -1), (-1, 1))


def pattern(t):
    color = t % 7
    if color:
        return PATTERNS[color-1]
    return PATTERNS[(t//7 % 13) % 6]


def shell_parities():
    center = (1, 2)
    cells = [(center[0]+a, center[1]+b) for a,b in OFFSETS]
    assert {((i+3*j) % 7) for i,j in cells} == set(range(1, 7))
    triples = [(i, j, i+j) for i,j in cells]
    for group in zip(*triples):
        assert sorted(Counter(group).values()) == [2, 2, 2]
    desired = [1 ^ (pattern(i+3*j).bit_count() % 2) for i,j in cells]
    assert sum(desired) % 2 == 1
    sites = sorted({(layer, v) for triple in triples for layer, v in enumerate(triple)})
    coords = [[sites.index((layer,v)) for layer,v in enumerate(triple)] for triple in triples]
    errors = Counter()
    for bits in product(range(2), repeat=len(sites)):
        loss = sum((bits[a]^bits[b]^bits[c]) != want for (a,b,c),want in zip(coords,desired))
        errors[loss] += 1
    assert errors == {1: 96, 3: 320, 5: 96}
    return sum(errors.values())


def table_control(p):
    # One source clause has three A sites and six addresses in each private layer.
    active = ({0, 2, p-6}, {1, 40, 503, 1007, 1500, p-1}, {0, 91, 502, 1000, 1521, p-1})
    assert all(0 <= j < p for group in active for j in group)
    total_active = sum(map(len, active))
    assert total_active == 15
    masks = [bytearray(int(j in group) for j in range(p)) for group in active]
    prior = [[0]*p for _ in range(3)]
    posterior = [[0]*p for _ in range(3)]
    edits = [[0]*p for _ in range(3)]
    observed_errors = [[0]*p for _ in range(3)]
    # Repeat the 91-cell period along the unreduced integer coordinate i+3j.
    tile = [pattern(t) for t in range(91)]
    assert all(pattern(t+91) == pattern(t) for t in range(182))
    spins = [[2*((w >> k)&1)-1 for w in range(8)] for k in range(3)]
    for step in (1, 3, -2):
        assert sorted((t*step) % 91 for t in range(91)) == list(range(91))
        assert all(abs(sum(spins[k][tile[t*step % 91]] for t in range(91))) == 1
                   for k in range(3))
    words = [[((v*v + d*v + 19*d).bit_count() % 2) for v in range(p)] for d in (3,5,7)]
    affected = bytearray(p*p)
    row, col, diag = masks
    for i in range(p):
        base = i*p
        for j in range(p):
            z = (i+j) % p
            before = tile[(i+3*j) % 91]
            after = before
            if row[i] or col[j] or diag[z]:
                affected[base+j] = 1
                # Exercise simultaneous arbitrary changes at intersections as well as lines.
                after = (i*i + 3*j + i*j + 5*z) % 8
                edits[0][i] += 1
                edits[1][j] += 1
                edits[2][z] += 1
            prior[0][i] += spins[0][before]
            prior[1][j] += spins[1][before]
            prior[2][z] += spins[2][before]
            posterior[0][i] += spins[0][after]
            posterior[1][j] += spins[1][after]
            posterior[2][z] += spins[2][after]
            desired = 1 ^ (after.bit_count() % 2)
            if words[0][i] ^ words[1][j] ^ words[2][z] != desired:
                observed_errors[0][i] += 1
                observed_errors[1][j] += 1
                observed_errors[2][z] += 1
    touched = sum(affected)
    assert 0 < touched <= total_active*p
    assert all(sum(counts) == touched for counts in edits)
    worst_before = max(abs(x) for group in prior for x in group)
    assert 91*worst_before <= p+182*91
    worst_after = 0
    for k,group in enumerate(active):
        for v in range(p):
            if v in group:
                assert edits[k][v] == p
                continue
            assert edits[k][v] <= total_active-len(group)
            assert abs(posterior[k][v]-prior[k][v]) <= 2*edits[k][v]
            worst_after = max(worst_after, abs(posterior[k][v]))
    assert 50*worst_after < p

    occupied = bytearray(p*p)
    displacements = [a*p+b for a,b in OFFSETS]
    assert len(set(displacements)) == 6
    shells = clean = 0
    for i in range(1, p-1):
        # 5 is the inverse of 3 modulo 7.
        start = 1 + (-5*i-1) % 7
        for j in range(start, p-1, 7):
            center = i*p+j
            assert not occupied[center] and (i+3*j) % 7 == 0
            occupied[center] = 1
            dirty = False
            for d in displacements:
                address = center+d
                assert not occupied[address]
                occupied[address] = 1
                dirty |= bool(affected[address])
            shells += 1
            clean += not dirty
    # At most one shell is spoiled per overwritten cell, even across cyclic sum wraps.
    assert sum(occupied) == 7*shells
    assert 7*shells >= (p-2)*(p-8)
    assert clean >= shells-touched
    assert 8*(shells-total_active*p) > p*p
    assert 8*clean > p*p
    for k,group in enumerate(active):
        assert sum(e for v,e in enumerate(observed_errors[k]) if v not in group) >= clean
        assert 8*max(e for v,e in enumerate(observed_errors[k]) if v not in group) >= p
    return shells, clean, touched, worst_before, worst_after


if __name__ == '__main__':
    print('Local assignment parities:', shell_parities())
    print('Interior shells, clean shells, exposed cells and maximum biases before/after:',
          *table_control(2003))
