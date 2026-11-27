"""Exact controls for the affine cut section with named clause-loss readout pairs."""

from fractions import Fraction
from itertools import combinations, product


def label_masks(k, loss):
    # All path bits, direct shares, tuple indicators, and binary sums in the gates.
    words = [((p << k) | x) for x in range(1 << k) if x.bit_count() % 2 == loss
             for p in range(2)]
    observations = []
    groups = []
    for w in words:
        bits = [(w >> k) & 1]
        shares = [(w >> i) & 1 for i in range(k)]
        for s in shares:
            bits.append(bits[-1] ^ s)
        row = bits + shares
        local_scope = [None] * len(row)
        for i, s in enumerate(shares):
            tuples = [(x, y, x ^ y) for x, y in product(range(2), repeat=2)]
            actual = (bits[i], s, bits[i+1])
            for atoms in ([t for t in tuples], *([t for t in tuples if t[j]]
                                                 for j in range(3))):
                for h in range(len(atoms)):
                    row.extend([int(actual == atoms[h]), int(actual in atoms[:h+1])])
                    local_scope.extend([i, i])
        observations.append(row)
        groups = local_scope
    cols = [sum(row[i] << j for j, row in enumerate(observations))
            for i in range(len(groups))]
    return words, cols


def paths():
    k = 4
    zero, one = [label_masks(k, z) for z in (0, 1)]
    w0, c0 = zero
    w1, c1 = one
    assert len(w0) == len(w1) == 16
    assert (c0[0] ^ c0[k]).bit_count() == 0
    assert (c1[0] ^ c1[k]).bit_count() == 16
    assert all(a.bit_count() == b.bit_count() for a,b in zip(c0,c1))
    pairs = changed = 0
    for i,j in combinations(range(len(c0)), 2):
        z0 = (c0[i]^c0[j]).bit_count()
        z1 = (c1[i]^c1[j]).bit_count()
        # Weighted enumeration at p=3/8 in the two endpoint laws.
        mean = Fraction(5*z0+3*z1, 8*16)
        assert mean == Fraction(z0,16) + Fraction(3,8)*Fraction(z1-z0,16)
        changed += z1 != z0
        pairs += 1
    # For each local event, adding the value of any one share has a parity-blind
    # law. This models a shared output read at the other host after its pad twirl.
    mixed = 0
    for a,b in zip(c0,c1):
        for i in range(k):
            masks = [sum(((w>>i)&1)<<j for j,w in enumerate(words))
                     for words in (w0,w1)]
            assert (a & masks[0]).bit_count() == (b & masks[1]).bit_count()
            mixed += 1
    # Two independent pads across clauses: even maximally correlated declared
    # losses do not change the pair expectation (condition on the parities).
    locs = (0, k, 2*k, 2*k+3, len(c0)-2)
    for i,j in product(locs,repeat=2):
        expected = c0[i].bit_count()*c0[j].bit_count()
        for cx,cy in product((c0,c1),repeat=2):
            observed = sum(((cx[i]>>u)&1)*((cy[j]>>v)&1)
                           for u,v in product(range(16),repeat=2))
            assert observed == expected
    return pairs, changed, mixed


def controls(v, demand):
    return any((v*a*b, (1-v)*c*d) == demand for a,b,c,d in product(range(2),repeat=4))


def universal_program():
    words = list(product(range(2), repeat=3))
    control_ok = {(v, q): controls(v, q) for v in (0,1)
                  for q in ((0,0),(0,1),(1,0))}
    allowed = {}
    for selector, values in product(range(2), words):
        a,b,c = values
        allowed[selector,values] = any(((1-selector) or a or y) and
                                       ((1-y) or b or c) for y in range(2))
    checked = 0
    for mask in range(256):
        possible = []
        for word in words:
            clauses_ok = True
            for i,forbidden in enumerate(words):
                literals = tuple(int(a != b) for a,b in zip(word,forbidden))
                want = (1,0) if mask>>i&1 else (0,1)
                clauses_ok &= any(control_ok[s,want] and allowed[s,literals] for s in (0,1))
            if clauses_ok:
                possible.append(word)
        for partial in product((-1,0,1),repeat=3):
            def matches(w):
                return all(p == -1 or p == a for p,a in zip(partial,w))
            direct = any(matches(w) and not (mask>>i&1) for i,w in enumerate(words))
            pins = {(1):(1,0), (0):(0,1), (-1):(0,0)}
            realized = any(all(control_ok[v,pins[p]] for v,p in zip(w,partial))
                           for w in possible)
            assert direct == realized
            checked += 1
    return checked


def couplings():
    count = 0
    grid = [Fraction(j, 12) for j in range(13)]
    for q,p in product(grid,repeat=2):
        joint = (1-max(q,p), max(p-q,0), max(q-p,0), min(p,q))
        assert min(joint) >= 0 and sum(joint) == 1
        assert joint[2] + joint[3] == q and joint[1] + joint[3] == p
        assert joint[1] + joint[2] == abs(p-q)
        count += 1
    return count


if __name__ == '__main__':
    print('Path pairs, parity-sensitive pairs, and mixed marginals:', paths())
    print('Programmed formulas and partial assignments:', universal_program())
    print('Exact target-bit couplings:', couplings())
