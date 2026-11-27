"""Affine sections of majority fibres and local loss-nonincreasing substitutions."""

from itertools import combinations, product
from operator import eq, le


def parity(x):
    return x.bit_count() & 1


def star(bits, vote):
    u, v = bits & 1, bits >> 1
    flips = u*(1 ^ v) | ((1 ^ u)*v << 1) | (u*v << 2)
    return flips ^ (7*vote)


def raw(word, clauses):
    return sum(all((word >> (abs(l)-1) & 1) == int(l < 0) for l in row) for row in clauses)


def majority_clauses(shares, output):
    rows = []
    for a,b in combinations(shares, 2):
        rows.extend(((-a,-b,output), (a,b,-output)))
    return rows


def linear_coordinates(n, votes):
    # Row i describes physical bit i as an affine function of 3n share sites.
    rows = [(1 << i, 0) for i in range(3*n)] + [(0, votes >> i & 1) for i in range(n)]
    for support, shift in ((tuple(range(4*n)), 0), ((0,4,8,9,11), 1), ((1,2,5,7,10), 0)):
        mask = 0
        for i in support:
            a, b = rows[i]
            mask ^= a
            shift ^= b
        rows.append((mask, shift))
    return rows


def encode(shares, rows):
    return sum((parity(shares & a) ^ b) << i for i,(a,b) in enumerate(rows))


def shares_at(parameters, votes, n):
    return sum(star(parameters >> (2*i) & 3, votes >> i & 1) << (3*i) for i in range(n))


def fibre_checks():
    n = 3
    fullmask = (1 << (4**n))-1
    single, double, cubes, physical_forms = 0, 0, 0, 0
    accepted_canonical = set()
    for votes in range(1 << n):
        forms = linear_coordinates(n, votes)
        shares = [shares_at(y, votes, n) for y in range(4**n)]
        words = [encode(s, forms) for s in shares]
        assert len(set(words)) == len(set(shares)) == 4**n
        clauses = [c for i in range(n)
                   for c in majority_clauses((3*i+1,3*i+2,3*i+3), 3*n+i+1)]
        for y, (s, w) in enumerate(zip(shares, words)):
            assert raw(w, clauses) == 0
            directions = []
            for i in range(n):
                # Toggle one symbol choice to another and hold its new direction
                # fixed over this cube. The physical probes move with the shares.
                alt = shares[y ^ (1 << (2*i))]
                directions.append(encode(alt,forms) ^ w)
            cube = {w}
            for direction in directions:
                cube |= {z ^ direction for z in cube}
            assert len(cube) == 2**n and cube <= set(words)
            cubes += 1
        pts = {s for s in shares if all(parity(s >> (3*i) & 7) == (votes >> i & 1)
                                         for i in range(n))}
        unanimous = sum(7*(votes >> i & 1) << (3*i) for i in range(n))
        assert pts == {unanimous}
        # Old test NAE on the three outputs, implemented by two proper clauses.
        if raw(votes, [(1,2,3), (-1,-2,-3)]) == 0:
            accepted_canonical.add(encode(unanimous, forms))

        # All physical affine functionals pull back to linear share masks plus
        # a constant on this witness fibre. Enumerate every physical form and
        # verify its evaluation signature on all 64 words.
        truth = [sum(parity(s & a) << j for j,s in enumerate(shares)) for a in range(1 << (3*n))]
        coord_truth = [sum((w >> i & 1) << j for j,w in enumerate(words)) for i in range(len(forms))]
        pull = [(0, 0, 0)]
        for (a, b), coord in zip(forms, coord_truth):
            pull += [(v ^ a, c ^ b, sig ^ coord) for v,c,sig in pull]
        assert all(sig == (truth[v] ^ (fullmask if c else 0)) for v,c,sig in pull)
        physical_forms += len(pull)
        # Consequently a physical pair pulls back to either rank 0/1 or one
        # of the tested rank-two spans. For each span, all four right sides
        # are tested. Every distinct span occurs once at a < b < a XOR b.
        for a in range(1,len(truth)):
            sa = truth[a]
            for fibre in (sa, sa ^ fullmask):
                assert not fibre or fibre.bit_count() >= 4**(n-1)
                single += 1
            for b in range(a+1,len(truth)):
                if b >= a ^ b:
                    continue
                sb = truth[b]
                for x in (sa, sa ^ fullmask):
                    for z in (sb, sb ^ fullmask):
                        count = (x & z).bit_count()
                        assert not count or count >= 4**(n-2)
                        double += 1
        # A specified share pinned opposite its vote fixes its entire local
        # star point. This attains the sharp bound for every d up through n.
        for d in range(n+1):
            assert sum(all((s >> (3*i) & 1) != (votes >> i & 1) for i in range(d))
                       for s in shares) == 4**(n-d)
    assert len(accepted_canonical) == 6
    return cubes, physical_forms, single, double


def local_map(nlocal, nboundary, rows, before, target, equal=False):
    """Find a boundary-independent map, comparing every feasible exterior."""
    compare = eq if equal else le
    losses = [[raw(x | v << nlocal, rows) for v in range(1 << nboundary)]
              for x in range(1 << nlocal)]
    table = {}
    for x in range(1 << nlocal):
        exterior = [v for v in range(1 << nboundary) if before(x, v)]
        if not exterior:
            continue
        for y in range(1 << nlocal):
            if all(before(y,v) and target(y,v) and compare(losses[y][v], losses[x][v]) for v in exterior):
                table[x] = y
                break
        else:
            return None
    return table


def substitution_checks():
    # Two separate output occurrences, with both vote-gate packets on the
    # same three shares. Each old boundary clause sees just one output.
    nlocal, nboundary = 5, 4
    gates = majority_clauses((1,2,3),4) + majority_clauses((1,2,3),5)
    rows = gates + [(4,6,7), (-5,8,9)]
    free = lambda x,v: True
    unanimous = lambda y,v: y in (0,31)
    chosen = local_map(nlocal, nboundary, rows, free, unanimous)
    assert chosen is not None
    for x,v in product(range(1 << nlocal), range(1 << nboundary)):
        # Independent explicit construction retains the old majority and
        # repairs both copies, whether or not the table picks that same y.
        y = 31 if (x & 7).bit_count() >= 2 else 0
        for out in (y,chosen[x]):
            assert unanimous(out,v) and raw(out | v << nlocal,rows) <= raw(x | v << nlocal,rows)
    assert local_map(nlocal,nboundary,rows,free,unanimous,equal=True) is None
    # If both opposing copies receive two independently chargeable old tests,
    # a word with exactly one erroneous output can beat every unanimous block.
    assert local_map(nlocal,nboundary,gates+2*[(4,6,7),(-5,8,9)],free,unanimous) is None
    # A map using an unknown exterior to choose a new bit would pass the
    # weaker per-boundary existence test, but fails the block-only search.
    boundary_eq = lambda y,v: y == v
    assert local_map(1,1,[],free,boundary_eq) is None
    assert local_map(1,1,[],boundary_eq,boundary_eq) == {0:0, 1:1}
    return (1 << nlocal)*(1 << nboundary)


if __name__ == "__main__":
    c,p,s,d = fibre_checks()
    print(f"{c} pointwise affine cubes and {p} physical-form pullbacks with linear probes.")
    print(f"Sharp fibre bound for {s} rank-one and {d} rank-two share sections, all right sides.")
    print(f"{substitution_checks()} two-output boundary comparisons and three scope controls passed.")
