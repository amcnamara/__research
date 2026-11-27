"""Exact checks for unsigned matroid contraction and the actual NAE parity code."""

from fractions import Fraction
from itertools import combinations, product


def dot(row, seed):
    return (row & seed).bit_count() % 2


def extend(space, value):
    return space | {v ^ value for v in space}


def spaces(rank):
    seen = {frozenset({0})}
    for value in range(1, 1 << rank):
        seen.update(extend(s, value) for s in tuple(seen))
    return seen


def colour_quotient(directions, flat, q):
    def search(i, spans):
        if i == len(directions):
            return True
        d = directions[i]
        for j in range(q):
            if d not in spans[j]:
                new = spans.copy()
                new[j] = extend(spans[j], d)
                if search(i+1, new):
                    return True
        return False
    return search(0, [flat]*q)


def concentration_control():
    rows = [1, 2, 3, 4, 8, 16, 20]
    scopes = [(0, 1, 2)]*3+[(2, 3, 4), (0, 4, 5), (1, 5, 6)]
    signs = [0, 1, 3, 6, 4, 5]
    pairs = [(sites[i], sites[j], dot((1<<i) | (1<<j), flip))
             for sites, flip in zip(scopes, signs) for i, j in combinations(range(3), 2)]
    directions = [rows[i] ^ rows[j] for i, j, _ in pairs]
    q = 4
    flat = max(spaces(5), key=lambda s: sum(d in s for d in directions)-q*(len(s).bit_length()-1))
    other = [d for d in directions if d not in flat]
    assert len(flat) == 4 and len(other) == 9 and colour_quotient(other, flat, q)
    signatures = {}
    for seed in range(32):
        signatures.setdefault(tuple(dot(d, seed) for d in sorted(flat)), []).append(seed)
    minimum = len(scopes)
    checks = 0
    for offset in range(1 << len(rows)):
        def spin(i, seed):
            return dot(rows[i], seed) ^ ((offset >> i) & 1)
        for cell in signatures.values():
            additive = sum((-1)**(s ^ spin(i, cell[0]) ^ spin(j, cell[0]))
                           for i, j, s in pairs if rows[i] ^ rows[j] in flat)
            cell_mean = Fraction(len(scopes)+additive, 4)
            minimum = min(minimum, cell_mean)
            scores = [sum(len({spin(v, seed) ^ ((f>>pos)&1) for pos, v in enumerate(t)}) == 1
                          for t, f in zip(scopes, signs)) for seed in cell]
            assert cell_mean == Fraction(sum(scores), len(cell))
            centered = [4*score-len(scopes)-additive for score in scores]
            mgf = sum(Fraction(2)**z for z in centered)/len(cell)
            assert mgf**q <= ((Fraction(2)**q+Fraction(2)**(-q))/2)**len(other)
            checks += 1
    classes = {}
    for i, row in enumerate(rows):
        classes.setdefault(min(row ^ d for d in flat), []).append(i)
    internal_opt = 0
    for sites in classes.values():
        within = [(i, j, s) for i, j, s in pairs if i in sites and j in sites]
        internal_opt += min(sum((-1)**(a[sites.index(i)] ^ a[sites.index(j)] ^ s)
                                for i, j, s in within) for a in product((0, 1), repeat=len(sites)))
    assert minimum == Fraction(len(scopes)+internal_opt, 4)
    return checks


def check_native_kernel():
    old = [(0, 1, 2), (0, 1, 2), (1, 2, 3)]
    all_edges = tuple(combinations(range(4), 2))
    # Last reference is dummy, with independent seed at bit 4.
    ref_forms = [sum(1 << j for j in t) for t in old]+[1 << 4]
    cross = sum(ref_forms[i] != ref_forms[j] for i, j in all_edges)
    assert cross == 5
    n_nonfree = 2*len(old)+len(all_edges)
    checks = 0
    for syndrome in range(1 << n_nonfree):
        costs = []
        prefixes = []
        for seed in range(32):
            bits = [seed >> i & 1 for i in range(5)]
            split, refs = [], []
            for k, (a, b, c) in enumerate(old):
                split.append(bits[a] ^ bits[b] ^ (syndrome>>k & 1))
                refs.append(split[-1] ^ bits[c] ^ (syndrome>>(len(old)+k) & 1))
            refs.append(bits[4])
            parity_pattern = []
            cost = 0
            for k, (i, j) in enumerate(all_edges):
                z = refs[i] ^ refs[j] ^ (syndrome>>(2*len(old)+k) & 1)
                parity_pattern.append(refs[i] ^ refs[j] ^ z)
                cost += sum(refs[i] == 1-refs[j] == (z ^ b) for b in (0, 1))
            assert cost == sum(refs[i] != refs[j] for i, j in all_edges)
            costs.append(cost)
            prefixes.append(tuple(parity_pattern))
        assert len(set(prefixes)) == 1
        assert Fraction(sum(costs), 32) >= Fraction(cross, 2)
        checks += 1
    return checks


def restrict(word, sites):
    return sum(((word >> site) & 1) << j for j, site in enumerate(sites))


def raw_enlargement(cell, scopes, forbidden, universe):
    equations = []
    for sites, bad in zip(scopes, forbidden):
        projection = {restrict(x, sites) for x in cell}
        if bad not in projection:
            separator = next(u for u in range(1, 8)
                             if all(dot(u, v) != dot(u, bad) for v in projection))
            ambient = sum(1 << i for j, i in enumerate(sites) if (separator >> j) & 1)
            equations.append((ambient, 1 ^ dot(separator, bad)))
    return {x for x in universe if all(dot(row, x) == rhs for row, rhs in equations)}


def check_raw_enlargement():
    universe = range(16)
    scopes = ((0, 1, 2), (0, 2, 3))
    cells = {frozenset(x ^ offset for x in space)
             for space in spaces(4) for offset in universe}
    checks = 0
    for cell in cells:
        for forbidden in product(range(8), repeat=2):
            bigger = raw_enlargement(cell, scopes, forbidden, universe)
            assert cell <= bigger
            for sites, bad in zip(scopes, forbidden):
                before = sum(restrict(y, sites) == bad for y in cell)
                after = sum(restrict(y, sites) == bad for y in bigger)
                assert after*len(cell) <= before*len(bigger)
            checks += 1
    # Four protected even words on one triple require its one ternary parity.
    # The remaining clause goes from a one-dimensional to a full projection.
    cell = {x for x in range(32) if dot(x, 7) and dot(x, 9) == dot(x, 17) == 0}
    scopes = ((0, 1, 2),)*4 + ((0, 3, 4),)
    forbidden = (0, 3, 5, 6, 0)
    larger = raw_enlargement(cell, scopes, forbidden, range(32))
    assert (len(cell), len(larger)) == (4, 16)
    for proposal, expected in ((cell, Fraction(1, 2)), (larger, Fraction(1, 8))):
        assert Fraction(sum(restrict(x, sites) == bad for x in proposal
                            for sites, bad in zip(scopes, forbidden)), len(proposal)) == expected
    return checks


def raw_character_control():
    scopes = ((0, 1, 2),)*2 + ((1, 2, 3),)
    rows = (1, 2, 3, 4)
    terms = []
    for sites in scopes:
        for subset in range(1, 8):
            direction = 0
            for j, site in enumerate(sites):
                if subset >> j & 1:
                    direction ^= rows[site]
            terms.append(direction)
    q = 5
    flat = max(spaces(3), key=lambda s: sum(d in s for d in terms)-q*(len(s).bit_length()-1))
    remain = [d for d in terms if d not in flat]
    assert flat and remain and colour_quotient(remain, flat, q)
    cells = {}
    for y in range(8):
        cells.setdefault(tuple(dot(v, y) for v in sorted(flat)), []).append(y)
    checked = 0
    for forbidden in product(range(8), repeat=3):
        for cell in cells.values():
            residual = []
            constant = None
            for y in cell:
                word = sum(dot(row, y) << i for i, row in enumerate(rows))
                signs = [(-1)**dot(restrict(word, sites)^bad, u)
                         for sites, bad in zip(scopes, forbidden) for u in range(1, 8)]
                loss = sum(restrict(word, t) == b for t, b in zip(scopes, forbidden))
                assert len(scopes)+sum(signs) == 8*loss
                fixed = sum(s for d, s in zip(terms, signs) if d in flat)
                assert constant is None or fixed == constant
                constant = fixed
                residual.append(sum(signs)-fixed)
            assert sum(residual) == 0
            mgf = sum(Fraction(2)**z for z in residual)/len(cell)
            assert mgf**q <= ((Fraction(2)**q+Fraction(2)**(-q))/2)**len(remain)
            checked += 1
    return checked


def raw_syndrome_control():
    scopes = ((0, 1, 2), (0, 3, 4), (1, 3, 5), (2, 4, 5))
    parities = [sum(1 << i for i in sites) for sites in scopes]
    fibers = {}
    for x in range(64):
        syndrome = sum(dot(x, row) << i for i, row in enumerate(parities))
        fibers.setdefault(syndrome, []).append(x)
    assert len(fibers) == 8
    for desired in range(16):
        forbidden = [1 ^ ((desired >> i) & 1) for i in range(4)]
        for sigma, words in fibers.items():
            loss = sum(restrict(x, sites) == bad for x in words
                       for sites, bad in zip(scopes, forbidden))
            assert Fraction(loss, len(words)) == Fraction((sigma ^ desired).bit_count(), 4)
        assert min((sigma ^ desired).bit_count() for sigma in fibers) == desired.bit_count()%2
    # Private outputs split four binary ORs around an arbitrarily signed cycle.
    edges = ((0, 1), (1, 2), (2, 3), (3, 0))
    flips = (0, 2, 3, 1)
    for syndrome in range(16):
        loss = 0
        for x in range(16):
            z = [dot(x, (1 << i) | (1 << j)) ^ (syndrome>>k & 1)
                 for k, (i, j) in enumerate(edges)]
            for e, pair in enumerate(edges):
                row = restrict(x, pair) | (z[e]<<2)
                loss += sum(row == flips[e] | (b<<2) for b in (0, 1))
        assert Fraction(loss, 16*2*len(edges)) == Fraction(1, 8)


def original_moment_control():
    scopes = [(0,1,2), (3,4,5), (6,7,8), (9,10,11)]
    masks = [sum(1 << i for i in scope) for scope in scopes]
    # The last two checks span three variable sites each, spread over three different clauses.
    checks = [3, (1<<3)|(1<<6)|(1<<9), (1<<4)|(1<<7)|(1<<10)]
    dual = {0}
    for row in checks:
        dual = extend(dual, row)
    two_clause_words = {w for w in dual if any(w & ~(a | b) == 0 for a, b in product(masks, repeat=2))}
    assert two_clause_words == {0, 3}
    survivors = scopes[1:]
    moments = []
    for signing in (0, 11, 341, 1365):
        totals = [[0]*4 for _ in range(8)]
        for x in range(1 << 12):
            syndrome = sum(dot(x, row) << i for i, row in enumerate(checks))
            loss = sum(not restrict(x ^ signing, triple) for triple in survivors)
            for power in range(4):
                totals[syndrome][power] += loss**power
        for power in (0, 1, 2):
            assert len({t[power] for t in totals}) == 1
        moments.extend(t[3] for t in totals)
    assert len(set(moments)) > 1
    # A rare planted atom makes every nonconstant local correlation exactly its mass in magnitude.
    weights = [1]*64
    weights[37] += 8
    for mask in range(1, 64):
        observed = sum(weight * (-1)**dot(mask,x) for x, weight in enumerate(weights))
        assert abs(observed) == 8
    return 4*3*8, 63


if __name__ == '__main__':
    print('Offset/cell means and Holder estimates:', concentration_control())
    print('Native parity cosets with full synchronization check:', check_native_kernel())
    print('Raw 3SAT affine enlargements:', check_raw_enlargement())
    print('Raw seven-character cell checks:', raw_character_control())
    raw_syndrome_control()
    print('Raw full-triple parity controls: 128 cell means and 16 binary-clause parity fibers')
    print('Native projected moments and rare-atom correlations:', *original_moment_control())
