"""Finite exact controls for the NAE/packing overlap of the routed apex probe."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import prod, sqrt


def greedy_rows(rows, pin):
    # A deleted owner must never be a site pinned to one.
    blocked = {pin[0]} if pin is not None and pin[1] else set()
    chosen = []
    for row in rows:
        if blocked.isdisjoint(row):
            chosen.append(row)
            blocked.update(row)
    return chosen


def deletion_check(rows, covers, packings, costs, pin):
    chosen = greedy_rows(rows, pin)
    forbidden = sum(pin is not None and pin[1] and pin[0] in r for r in rows)
    assert 7*len(chosen) >= len(rows)-forbidden
    row_masks = [sum(1 << i for i in row) for row in chosen]
    row_costs = [sum(costs[i] for i in row) for row in chosen]
    weight = lambda word: prod(h for i, h in enumerate(costs) if word >> i & 1)
    images = Counter()
    for w in covers:
        owners = [mask & w for mask in row_masks]
        assert all(owner.bit_count() == 1 for owner in owners)
        for erased in range(1 << len(chosen)):
            removed = [j for j in range(len(owners)) if erased >> j & 1]
            image = w ^ sum(owners[j] for j in removed)
            assert image in packings
            assert [j for j, mask in enumerate(row_masks) if not (image & mask)] == removed
            images[image] += weight(w) / prod(row_costs[j] for j in removed)
    assert all(mass <= weight(image) for image, mass in images.items())
    lhs = sum(weight(w) for w in packings)
    rhs = sum(weight(w) for w in covers) * prod(1 + 1/z for z in row_costs)
    assert lhs >= rhs
    assert prod(1+1/z for z in row_costs) >= (1+1/(3*max(costs)))**len(chosen)
    return len(chosen), lhs == rhs


def one_case(rows, pin=None, u=4096):
    n = max(max(row) for row in rows)+1
    words = [w for w in range(1 << n) if pin is None or (w >> pin[0] & 1) == pin[1]]
    degree = Counter(i for row in rows for i in row)
    assert max(degree.values()) <= 3
    row_masks = [sum(1 << i for i in row) for row in rows]
    assert all(mask.bit_count() == 3 for mask in row_masks)
    nae, independent, exact = set(), set(), set()
    by_load = defaultdict(list)
    a, b = {}, {}
    for w in words:
        k = [(mask&w).bit_count() for mask in row_masks]
        load = sum(d for i, d in degree.items() if w >> i & 1)
        assert load == sum(k)
        by_load[load].append(w)
        if all(z in (1, 2) for z in k):
            assert load >= len(rows)
            nae.add(w)
        if all(z <= 1 for z in k):
            assert load <= len(rows)
            independent.add(w)
        if k == [1]*len(rows):
            exact.add(w)
        mono = sum(z in (0, 3) for z in k)
        both = sum(z*(z-1)//2 for z in k)
        # At x_i=1 the data site agrees with the apex.
        physical_cut = sum((1+z)*(3-z) for z in k)
        loss = sum((z-1)**2 for z in k)
        assert loss == mono+both == 4*len(rows)-physical_cut
        a[w], b[w] = F(1, u**mono), F(1, u**both)
        assert a[w]*b[w] == F(1, u**loss)

    assert exact == nae & independent == nae & set(by_load[len(rows)])
    assert exact == independent & set(by_load[len(rows)])
    nx, ix, sx = len(nae), len(independent), len(exact)
    assert nx and ix
    j, sharp = deletion_check(rows, exact, independent, [F(1)]*n, pin)
    deletion_check(rows, exact, independent, [F(1+(i % 4), 2) for i in range(n)], pin)
    _, sharp_l = deletion_check(rows, exact, independent, [F(2)]*n, pin)

    a0 = sum(v*v for v in a.values())
    b0 = sum(v*v for v in b.values())
    total = sum(a[w]*b[w] for w in words)
    affinity2 = total**2/(a0*b0)
    flat2 = F(sx**2, nx*ix)
    assert sx <= total <= sx+F(len(words), u)
    error = F(len(words), u*u)
    assert nx <= a0 <= nx+error and ix <= b0 <= ix+error
    assert affinity2*(nx+error)*(ix+error) >= sx**2
    assert affinity2*nx*ix <= (sx+F(len(words),u))**2

    p, q = {w: a[w]**2/a0 for w in words}, {w: b[w]**2/b0 for w in words}
    diag = {w: min(p[w], q[w]) for w in words}
    d = sum(diag.values())
    assert d == 1 - sum(abs(p[w]-q[w]) for w in words)/2
    assert d**2 <= affinity2
    # Construct the residual product coupling after using all available diagonal mass.
    rr = [p[w]-diag[w] for w in words]
    cc = [q[w]-diag[w] for w in words]
    assert sum(rr) == sum(cc) == 1-d and not any(x*y for x, y in zip(rr, cc))
    if d != 1:
        assert all(diag[w]+x*sum(cc)/(1-d) == p[w] for w, x in zip(words, rr))
        assert all(diag[w]+y*sum(rr)/(1-d) == q[w] for w, y in zip(words, cc))
    else:
        assert p == q

    # At zero temperature the single load is a lossless compression for both comparisons.
    common_loads = []
    compressed_diag = F(0)
    for load, block in by_load.items():
        na, ia = (len(s.intersection(block)) for s in (nae, independent))
        if na*ia:
            common_loads.append(load)
            assert F(na*ia, nx*ix) == flat2
        compressed_diag += min(F(na,nx), F(ia,ix))
        # Cauchy-Schwarz for discarding all in-block labels at finite temperature.
        assert sum(a[w]*b[w] for w in block)**2 <= (
            sum(a[w]**2 for w in block)*sum(b[w]**2 for w in block))
    assert common_loads == ([len(rows)] if sx else [])
    assert compressed_diag == F(sx, max(nx, ix))
    if sx:
        assert flat2 <= F(3,4)**j
    return (sx, nx, ix, j), flat2, compressed_diag, affinity2, (sharp and sharp_l)


def local_compression():
    # Independently sum the interiors of native length-three paths at physical activity two.
    transfer = []
    for x, y in product(range(2), repeat=2):
        transfer.append(sum(2**((x != a)+(a != b)+(b != y)) for a,b in product(range(2),repeat=2)))
    assert transfer == [13, 14, 14, 13]
    u = F(14, 13)**2  # two independently routed paths per old edge
    for bits in product(range(2), repeat=3):
        vertex = [0]+[1-b for b in bits]
        physical = prod(transfer[2*vertex[i]+vertex[j]]**2 for i,j in combinations(range(4), 2))
        assert F(physical, 13**12)*u**(-4) == u**(-(sum(bits)-1)**2)
    for t in (0, 1):
        y_weights = [2**((y != 0)+(y != t)) for y in range(2)]
        assert F(y_weights[0],sum(y_weights)) == (F(1,5) if t == 0 else F(1,2))
    # Identical conditional lifting of the two logical laws preserves their Hellinger
    # affinity and maximum diagonal mass. Test individual endpoint/interior fibers.
    for x, y in product(range(2), repeat=2):
        raw = [2**((x != a)+(a != b)+(b != y)) for a,b in product(range(2),repeat=2)]
        kernel = [F(v,sum(raw)) for v in raw]
        p, q = F(2+x,9), F(3+y,11)
        assert sum(min(p*h,q*h) for h in kernel) == min(p,q)
        assert sum(kernel)**2*p*q == p*q
    return transfer


def check_one_deficit(masks, degrees, words, loads, losses, nae, packings, covers):
    m = len(masks)
    first_coefficient = [w for w in words if losses[w] == 1]
    below = {w for w in packings if loads[w] == m - 1}
    above = {w for w in nae if loads[w] == m + 1}
    assert not below & above and below | above == set(first_coefficient)
    unrepairable = 0
    for word in first_coefficient:
        low = word in below
        bad, = [r for r in masks if (word & r).bit_count() != 1]
        # Altering a site of degree >1 would damage another, already correct row.
        repairs = {word ^ (1 << i) for i, d in enumerate(degrees)
                   if d == 1 and bad >> i & 1 and (word >> i & 1) != low}
        neighbors = {w for w in covers if (word ^ w).bit_count() == 1}
        assert repairs == neighbors
        unrepairable += not repairs
    # The expansion at the original cut level has an integer coefficient
    # available from the two adjacent load sectors alone. Split at the first
    # site as well, to check the coefficient for a marked numerator.
    u = 19
    for mass_words in (words, [w for w in words if w & 1]):
        selected = set(mass_words)
        z = sum(F(1, u ** losses[w]) for w in mass_words)
        first_two = len(covers & selected) + F(len((below | above) & selected), u)
        assert 0 <= z - first_two <= F(len(mass_words), u * u)
    return len(first_coefficient), unrepairable


def kraft_system(masks, n, degrees, words, nae, packings, covers, activities):
    weights = {w: prod(z for i, z in enumerate(activities) if w >> i & 1) for w in words}
    for packing in packings:
        # The perfect extensions are leaves, including depth zero at a perfect word.
        assert sum(F(1, 3 ** (w ^ packing).bit_count()) for w in covers if w & packing == packing) <= 1
    for x in nae:
        assert sum(F(1, 2 ** (x ^ w).bit_count()) for w in covers if x & w == w) <= 1

    rhs_packing = rhs_nae = 0
    delta = max(degrees)
    for w in covers:
        rhs_packing += weights[w] * prod(1 + 1 / (3 * z) for i, z in enumerate(activities) if w >> i & 1)
        false_pairs = {row & ~w for row in masks}
        assert all(pair.bit_count() == 2 for pair in false_pairs)
        additions = {t for t in words if not t & w and all(t & pair != pair for pair in false_pairs)}
        assert {w | t for t in additions} == {x for x in nae if x & w == w}
        local = sum(weights[t] / F(2 ** t.bit_count()) for t in additions)
        rhs_nae += weights[w] * local
        # Integrating the occupancy lower bound, with a common lower activity.
        assert local ** (delta + 1) >= (1 + (delta + 1) * min(activities) / 2) ** (n - w.bit_count())

    s = sum(weights[w] for w in covers)
    total_packing = sum(weights[w] for w in packings)
    total_nae = sum(weights[w] for w in nae)
    assert total_packing >= rhs_packing and total_nae >= rhs_nae
    assert (total_packing / s) ** delta >= (1 + 1 / (3 * max(activities))) ** len(masks)
    assert (total_nae / s) ** (delta * (delta + 1)) >= (
        1 + (delta + 1) * min(activities) / 2) ** (2 * len(masks))


def exhaustive_kraft():
    total = adjacent = unrepairable = 0
    for n in (3, 4, 5):
        triples = [sum(1 << i for i in row) for row in combinations(range(n), 3)]
        words = list(range(1 << n))
        for chosen in range(1, 1 << len(triples)):
            masks = [r for j, r in enumerate(triples) if chosen >> j & 1]
            degrees = [sum(r >> i & 1 for r in masks) for i in range(n)]
            if min(degrees) == 0 or max(degrees) > 3:
                continue
            cells = {w: [(w & r).bit_count() for r in masks] for w in words}
            covers = {w for w, k in cells.items() if min(k) == max(k) == 1}
            if not covers:
                continue
            packings = {w for w, k in cells.items() if max(k) <= 1}
            nae = {w for w, k in cells.items() if min(k) >= 1 and max(k) <= 2}
            loads = {w: sum(k) for w, k in cells.items()}
            losses = {w: sum((j - 1) ** 2 for j in k) for w, k in cells.items()}
            for activities in ([F(1)] * n, [F(2 + i, 3) for i in range(n)]):
                kraft_system(masks, n, degrees, words, nae, packings, covers, activities)
            near, dead = check_one_deficit(masks, degrees, words, loads, losses, nae, packings, covers)
            adjacent += near
            unrepairable += dead
            total += 1
    assert total == 246 and 0 < unrepairable < adjacent
    return total, adjacent, unrepairable


if __name__ == '__main__':
    # The first graph has a plane K4 incidence drawing after subdividing its six edges.
    edges = list(combinations(range(4),2))
    k4 = [tuple(e for e, ends in enumerate(edges) if v in ends) for v in range(4)]
    # A planar row chain with private leaves, and a forced-one pin disk with its
    # unique satisfying word p=1,z=w=y=0. Mark z=1 is a genuine impossible branch.
    chain = [(i,i+1,5+i) for i in range(4)]
    forced = [(0,1,2),(0,2,3),(0,3,1)]
    disjoint = [(0,1,2),(3,4,5),(6,7,8)]
    cases = [('K4',k4,None), ('K4 edge=1',k4,(0,1)), ('chain',chain,None),
             ('chain x=0',chain,(1,0)), ('chain x=1',chain,(1,1)),
             ('forced z=1',forced,(1,1)), ('disjoint',disjoint,None)]
    for name, rows, pin in cases:
        counts, flat, diag, soft, sharp = one_case(rows,pin)
        if name == 'disjoint':
            assert sharp and counts == (27,216,64,3)
        if name == 'forced z=1':
            assert counts[0] == 0 and flat == diag == 0
        print(f'{name}: (E,N,I,J)={counts}, hard A²={flat}, max diagonal={diag}, '
              f'finite A={sqrt(soft):.8f}')
    print('length-three physical transfers', local_compression())
    families, nearby, stuck = exhaustive_kraft()
    print(f'{families} satisfiable systems: both Kraft bounds at unit and unequal activities; '
          f'{nearby} one-deficit words, {stuck} without a one-bit repair')
