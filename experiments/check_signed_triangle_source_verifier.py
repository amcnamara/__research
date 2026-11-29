"""Independent finite controls for signed triangle rounding and missing polarities."""

from fractions import Fraction
from itertools import combinations, product
from math import acos, atan2, cos, hypot, pi, sin
from random import Random


def local(word, scope):
    return sum(((word >> variable) & 1) << index
               for index, variable in enumerate(scope))


def monochromatic(word, corners, scopes):
    return sum((local(word, scope) ^ corner) in (0, 7)
               for scope, corner in zip(scopes, corners))


def loss(word, corners, scopes):
    return sum(local(word, scope) == corner for scope, corner in zip(scopes, corners))


def site_pairs(word, corner):
    truth = word ^ corner
    return sum(((truth >> i) ^ (truth >> j)) & 1 for i, j in combinations(range(3), 2))


def edge_loss(left, right, truth, private, helper, decoration):
    # Evaluate the four conditional equality rows and the fifth helper row literally.
    rows = [(left, 1-right, h) for h in (truth, private)]
    rows.extend((1-left, right, h) for h in (truth, private))
    rows.append((truth, private, helper))
    if decoration is not None:
        rows.extend(((left, right, decoration), (1-left, 1-right, 1-decoration)))
    return sum(not any(row) for row in rows)


def native_lifts():
    checks = 0
    for truth, decorated, anchor, pad in product(range(8), range(2), range(2), range(2)):
        bits = tuple((truth >> j) & 1 for j in range(3))
        records = []
        for path in product(range(2), repeat=3):
            spins = (anchor, *path)
            energy = 0
            for i, signed_literal in enumerate(bits):
                choices = product(range(2), range(2), (0, 1) if decorated else (None,))
                energy += min(edge_loss(spins[i], spins[i+1], signed_literal, r, z, y)
                              for r, z, y in choices)
            for h in (pad, 1-pad):
                energy += not any((anchor, path[-1], h))
                energy += not any((1-anchor, 1-path[-1], h))
            records.append(energy)
        assert min(records) == int(truth == 0)
        checks += len(records)
    return checks


def elementary_identities():
    count = 0
    for x, f in product(range(8), repeat=2):
        k = site_pairs(x, f)
        assert k == site_pairs(x, f ^ 7)
        assert int(x == f) + int(x ^ 7 == f) == 1 - k // 2
        assert k in (0, 2)
        count += 1
    return count


def signed_cut_control(scopes):
    rng = Random(16047)
    q, hidden = 6, 0b100110
    # Give every clause a nonmonochromatic difference from the hidden witness.
    corners = [local(hidden, scope) ^ rng.randint(1, 6) for scope in scopes]
    assert loss(hidden, corners, scopes) == loss(hidden ^ 63, corners, scopes) == 0
    vectors = []
    for site in range(q):
        sign = 1 - 2*((hidden >> site) & 1)
        vectors.append((sign*100, sign*(2*site-5)))
    events = {0.0, 2*pi}
    for a, b in vectors:
        angle = atan2(b, a)
        events.update(((angle + pi/2) % (2*pi), (angle + 3*pi/2) % (2*pi)))
    rounded = expected_loss = 0.
    angles = sorted(events)
    for start, end in zip(angles, angles[1:]):
        t = (start+end)/2
        word = sum(int(a*cos(t)+b*sin(t)<0) << i for i, (a,b) in enumerate(vectors))
        weight = (end-start)/(2*pi)
        rounded += weight*sum(site_pairs(local(word,C),f) for C,f in zip(scopes,corners))
        expected_loss += weight*min(loss(word,corners,scopes), loss(word^63,corners,scopes))
    gram = angular = 0.
    for row,f in zip(scopes,corners):
        for i,j in combinations(range(3),2):
            a,b = vectors[row[i]]
            c,d = vectors[row[j]]
            polarity = 1-2*(((f >> i)^(f >> j)) & 1)
            correlation = max(-1., min(1., polarity*(a*c+b*d)/(hypot(a,b)*hypot(c,d))))
            gram += (1-correlation)/2
            angular += acos(correlation)/pi
    s = len(scopes)
    assert gram >= 15*s/8 and abs(rounded-angular) < 1e-8
    assert rounded >= .87856*gram and expected_loss <= s/2-rounded/4+1e-12
    assert Fraction(1,2) - Fraction(87,100)*Fraction(15,8)/4 == Fraction(59,640)
    assert 1 - Fraction(59,640)/Fraction(3,32) == Fraction(1,60)
    return len(angles)-1, round(gram,6), round(rounded,6)


def parity(word):
    return bin(word).count("1") % 2


def row_basis(scopes):
    pivots = {}
    chosen = []
    for i, scope in enumerate(scopes):
        v = sum(1 << j for j in scope)
        while v:
            j = v.bit_length()-1
            if j not in pivots:
                pivots[j] = v
                chosen.append(i)
                break
            v ^= pivots[j]
    return chosen


def hidden_polarity_controls(base):
    # A small dense control has all four frames at each scope, allowing exact moments.
    scopes = [scope for scope in base for _ in range(4)]
    frames = list(range(4))*len(base)
    basis = row_basis(scopes)
    q, s = 6, len(scopes)
    masks = [sum(1 << i for i in row) for row in scopes]
    words = range(1 << q)
    table = []
    for w in words:
        corners = [f if parity(f) != parity(w & mask) else f ^ 7
                   for f,mask in zip(frames,masks)]
        assert all(site_pairs(x,f) == site_pairs(x,g)
                   for f,g in zip(frames,corners) for x in range(8))
        candidates = [x for x in words if all(
            parity(x & masks[i]) != parity(corners[i]) for i in basis)]
        assert w in candidates and all(loss(x,corners,scopes) == 0 for x in candidates)
        losses = [loss(x,corners,scopes) for x in words]
        for x in words:
            assert losses[x] + losses[x^63] == monochromatic(x,frames,scopes) == s//4
        table.append(losses)
    for x in words:
        assert sum(row[x] for row in table) == len(words)*s//8
    for w in words:
        for i in range(q):
            assert all(abs(a-b) <= sum(i in row for row in scopes)
                       for a,b in zip(table[w], table[w^(1 << i)]))
    # Fix two adaptive parity queries, then choose the best of two transcript-specific words.
    # Enumerate all four leaves, removing transcript conditioning for a separate union bound.
    def transcript(w):
        first = parity(w & masks[0])
        second = parity(w & masks[4+4*first])
        return first, second
    leaves = {key:[w for w in words if transcript(w)==key] for key in product(range(2),repeat=2)}
    assert all(leaves.values())
    passing = lambda w,x: 32*table[w][x] < 3*s
    actual = budget = 0
    for ws in leaves.values():
        trial = (ws[0], ws[-1]^1)
        actual += sum(any(passing(w,x) for x in trial) for w in ws)
        budget += sum(passing(w,x) for w in words for x in trial)
    assert 0 < actual <= budget
    # Opposite original promises with identical frames in an exactly balanced finite control.
    # Two copies of a single planted row preserve its perfect solution; opposite polarities
    # in the two copies make every monochromatic triple pay exactly one.
    doubled_scopes = [scope for scope in scopes for _ in range(2)]
    planted = [f if parity(f) != parity(37 & mask) else f ^ 7 for f, mask in zip(frames, masks)]
    yes = [corner for corner in planted for _ in range(2)]
    no = [corner for f in frames for corner in (f, f ^ 7)]
    assert all((a ^ b) in (0, 7) for a, b in zip(yes, no))
    assert loss(37, yes, doubled_scopes) == 0
    no_losses = {loss(x, no, doubled_scopes) for x in words}
    assert no_losses == {len(doubled_scopes)//8}
    return s, len(basis), len(words)**2, actual, budget, no_losses.pop()


if __name__ == '__main__':
    all_scopes = list(combinations(range(6),3))
    print('local cut identities and minimizing named path tests', elementary_identities(), native_lifts())
    print('angular cells, Gram objective and integrated cut', *signed_cut_control(all_scopes))
    print('balanced rows, independent parity reads, actual losses, filtered/list counts, paired NO minimum',
          *hidden_polarity_controls(all_scopes))
