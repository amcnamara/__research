"""Exact literal and parity observations with a shared site switch and matching marks."""

from fractions import Fraction
from itertools import combinations, product
from math import comb


ODD = (1, 2, 4, 7)
NONZERO_EVEN = (3, 5, 6)


def corner_mask(row, character):
    return sum(1 << site for i, site in enumerate(row) if character & (1 << i))


def pack(corners):
    return sum(c << (3*i) for i, c in enumerate(corners))


def surviving(rows, marked, query):
    """Construct all surviving characters by their selected unmarked rows."""
    free = [j for j in query if j not in marked]
    holes = [j for j in query if j in marked]
    hole_sites = 0
    for j in holes:
        sites = corner_mask(rows[j], 7)
        assert not hole_sites & sites
        hole_sites |= sites
    total = {}
    for n in range(len(free)+1):
        for active in combinations(free, n):
            boundary = 0
            chars = dict.fromkeys(active, 7)
            for j in active:
                boundary ^= corner_mask(rows[j], 7)
            if boundary & ~hole_sites:
                continue
            partial = 0
            for j in holes:
                mask = sum(((boundary >> v) & 1) << i for i, v in enumerate(rows[j]))
                chars[j] = mask
                partial += mask not in (0, 7)
            total[pack(chars.get(j, 0) for j in query)] = Fraction((-1)**(n+partial), 3**partial)
    return total


def literal_counts(rows, marked, query):
    """Direct product of allowed literal corners and every switch on the observed sites."""
    sites = sorted({v for j in query for v in rows[j]})
    switches = [pack(sum(((x >> sites.index(v)) & 1) << i for i, v in enumerate(rows[j]))
                     for j in query) for x in range(1 << len(sites))]
    counts = [0]*8**len(query)
    for corners in product(*(NONZERO_EVEN if j in marked else ODD for j in query)):
        word = pack(corners)
        for switch in switches:
            counts[word ^ switch] += 1
    return counts


def transform(counts):
    values = counts.copy()
    step = 1
    while step < len(values):
        for start in range(0, len(values), 2*step):
            for i in range(start, start+step):
                a, b = values[i], values[i+step]
                values[i], values[i+step] = a+b, a-b
        step *= 2
    return values


def compare_counts(rows, marked, query):
    counts = literal_counts(rows, marked, query)
    moments = {i: Fraction(value, sum(counts)) for i, value in enumerate(transform(counts)) if value}
    assert moments == surviving(rows, marked, query)
    return counts


def prism(length):
    """Three edge colors serve as the variable parts. Each vertex is one clause row."""
    rows = [[None]*3 for _ in range(2*length)]
    for lane, i in product(range(2), range(length)):
        u, v = lane*length+i, lane*length+(i+1) % length
        rows[u][i % 2] = rows[v][i % 2] = lane*length+i
    for i in range(length):
        rows[i][2] = rows[length+i][2] = 2*length+i
    return rows


def check_prism(length, marked):
    rows = prism(length)
    n = len(rows)
    all_sites = [set(row) for row in rows]
    # Check mark distance at least three in the row-intersection graph.
    for i, j in combinations(marked, 2):
        assert all_sites[i].isdisjoint(all_sites[j])
        assert not any(s & all_sites[i] and s & all_sites[j] for s in all_sites)
    remaining = set(range(n)) - marked
    reached = {min(remaining)}
    while True:
        new = {j for j in remaining if any(all_sites[j] & all_sites[i] for i in reached)}
        if new == reached:
            break
        reached = new
    assert reached == remaining

    full = surviving(rows, marked, tuple(range(n)))
    sign = (-1)**len(remaining)
    assert full == {0: 1, 8**n-1: sign}
    checks = characters = 0
    for size in (1, 2, 3):
        for query in combinations(range(n), size):
            expected = surviving(rows, marked, query)
            assert expected == {0: 1}
            # Direct mask-by-mask switch cancellation and local corner expectations.
            masks = [[corner_mask(rows[j], c) for c in range(8)] for j in query]
            local = [[sum((-1)**((v & c).bit_count()) for v in
                          (NONZERO_EVEN if j in marked else ODD)) for c in range(8)] for j in query]
            for chars in product(range(8), repeat=size):
                boundary = 0
                for table, c in zip(masks, chars):
                    boundary ^= table[c]
                nonzero = not boundary and all(table[c] for table, c in zip(local, chars))
                assert nonzero == (not any(chars))
                characters += 1
            checks += 1
    # Every full string has density 1 + sign times its total parity character.
    # For a fixed all-zero verifier word, a failure means a forbidden 000 triple.
    masses = [comb(n, j)*(7**(n-j) + sign*(-1)**(n-j)) for j in range(n+1)]
    assert sum(masses) == 8**n
    for j in range(n):
        assert sum(comb(v, j)*masses[v] for v in range(j, n+1)) == comb(n, j)*8**(n-j)
    assert masses[n] != 1
    return checks, characters, n


def adaptive_control():
    rows, marked = prism(6), {0, 9}
    # The first reply selects the second row. The second reply selects the third.
    counts = {(j, k): compare_counts(rows, marked, (0, j, k))
              for j, k in product(range(1, 4), range(4, 8))}
    for a, b, c in product(range(8), repeat=3):
        hist = counts[1+a % 3, 4+b % 4]
        assert hist[pack((a, b, c))]*512 == sum(hist)
    return len(counts), 512


def verifier_control():
    """After a proper prefix, the unseen literal word has one prescribed parity."""
    def numerator(n, j, sign):
        return comb(n, j)*(7**(n-j)+sign*(-1)**(n-j))

    atoms = 0
    for n in range(1, 5):
        target = tuple((3*i+5) % 8 for i in range(n))
        counts = {sign: [0]*(n+1) for sign in (1, -1)}
        for word in product(range(8), repeat=n):
            sign = (-1)**sum((c ^ t).bit_count() for c, t in zip(word, target))
            counts[sign][sum(c == t for c, t in zip(word, target))] += 1
            atoms += 1
        for sign, hist in counts.items():
            assert [2*c for c in hist] == [numerator(n, j, sign) for j in range(n+1)]
    # On a 4096-row prism, satisfying every read row leaves just this residual loss.
    for reads, lower, upper in ((512, 0, 1), (1024, 491, 492), (1536, 999, 1000)):
        unseen = 4096-reads
        for sign in (1, -1):
            passing = sum(numerator(unseen, j, sign) for j in range(384))
            assert lower*8**unseen < 1000*passing < upper*8**unseen
    return atoms, 6


def star_control():
    rows = [(0, 1, 2), (0, 3, 4), (5, 1, 6), (7, 8, 2)]
    marked = {1, 2, 3}
    query = tuple(range(4))
    for size in (1, 2, 3):
        for q in combinations(query, size):
            assert len(set(compare_counts(rows, marked, q))) == 1
    counts = compare_counts(rows, marked, query)
    assert surviving(rows, marked, query) == {0: 1, pack((7, 1, 2, 4)): Fraction(1, 27)}
    assert set(counts) == {13, 14}
    parity = [0]*16
    for word, count in enumerate(counts):
        bits = [((word >> (3*j)) & 7).bit_count() % 2 for j in query]
        parity[sum(b << i for i, b in enumerate(bits))] += count
    assert len(set(parity)) == 1 and sum(parity) == len(ODD)*len(NONZERO_EVEN)**3*2**9
    return sum(counts), len(counts), parity[0]


if __name__ == "__main__":
    controls = [check_prism(6, {0, 9}), check_prism(8, {0, 5, 11})]
    print("Prism row sets, literal characters and factorial moments", tuple(map(sum, zip(*controls))))
    print("Adaptively selected literal tables and transcript atoms", adaptive_control())
    print("Residual verifier atoms and 4096-row passing bounds", verifier_control())
    print("Star elementary draws, literal words and common parity count", star_control())
