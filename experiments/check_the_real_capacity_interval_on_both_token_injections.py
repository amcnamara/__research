"""Test the two directional identities and wrong-pin collisions.

The compressed SAT input carries necessary K1 restrictions. This is not a
printout of the much larger regular syndrome. The range reader gets only
the original numbered tables, the candidate support, k and length.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from random import Random

from modular_transport_from_three_diagonal_bits import record
from shared_demand_sites_in_two_cubic_charge_graphs import Demands
from two_injections_for_growing_cubic_charge_demands import Injections, fit, holds
from two_real_capacities_on_numbered_token_rows import certify, verify, intersect
from shared_integer_from_numbered_cubic_tables import Space


def compressed(rows, beta):
    # The variable block of i is (2*i-2, 2*i-1). True is its second label.
    tables = {(3,): {(beta,)}}
    for row in rows:
        scope = tuple(2*abs(x)-1 for x in row)
        record(tables, scope, (v for v in product((0, 1), repeat=3)
                               if any(bool(b) == (x > 0) for b, x in zip(v, row))))
    return tables


def tiny(k=2, n=5):
    """Signed literals at permuted, mixed-polarity sites. Exhaust all placements."""
    rng = Random(21351)
    L = n + 2*k*(2*n-2)
    ids = list(range(L))
    rng.shuffle(ids)
    support = tuple((ids.pop(), i % 2) for i in range(n))
    chains = tuple(tuple((tuple(ids.pop() for _ in range(n)),
                          tuple(ids.pop() for _ in range(n-2))) for _ in range(k))
                   for _ in (0, 1))
    tables = {}
    for s, group in enumerate(chains):
        for edges, prefix in group:
            cur = edges[0]
            for a, b in zip(edges[1:-1], prefix, strict=True):
                record(tables, (cur, a, b), [(0, 0, 0), (1, 0, 1), (0, 1, 1)])
                cur = b
            record(tables, (cur, edges[-1]), [(1, 0), (0, 1)])
        for i, (x, bit) in enumerate(support):
            leaves = [e[i] for e, _ in group]
            for a in leaves:
                record(tables, (a, x), [(0, 0), (0, 1), (1, int(bit == s))])
            for a, b in combinations(leaves, 2):
                record(tables, (a, b), [(0, 0), (1, 0), (0, 1)])

    proof = verify(tables, support, chains, L)
    assert proof.bounds == (2, 3) and proof.errors == (Fraction(18, 2*38**2), Fraction(17, 2*38**2))
    bad = support[:-1]+((support[-1][0], 1-support[-1][1]),)
    assert verify(tables, bad, chains, L) is None
    assert verify(tables, support[:-1]+support[:1], chains, L) is None

    counts = [Counter() for _ in range(3)]
    erased = [tuple(sorted(e[0] for e, _ in group)) for group in chains]
    for drop in erased:
        assert verify({s: g for s, g in tables.items() if s != drop}, support, chains, L) is None
    for x in product((0, 1), repeat=n):
        for dest in product(range(n), repeat=2*k):
            a = {i: int(v == bit) for (i, bit), v in zip(support, x)}
            for j, d in enumerate(dest):
                edges, prefix = chains[j//k][j % k]
                a.update({i: int(h == d) for h, i in enumerate(edges)})
                a.update({i: int(d <= h) for h, i in enumerate(prefix, 1)})
            missed = {s for s, good in tables.items() if tuple(a[i] for i in s) not in good}
            for h, drop in enumerate((None, *erased)):
                if missed <= {drop}:
                    counts[h][sum(x)] += 1
    assert counts == [{2: 120, 3: 120}, {2: 132, 3: 144, 4: 12}, {1: 12, 2: 144, 3: 132}]
    print("All 20,000 site and destination tuples, intact and after each erasure", counts)


def signed_extremes(proof):
    """A signed affine combination obeys token equations outside the interval.

    It violates the explicit PSD directions at every site. No modular or
    global assertion is made about this token-only restriction.
    """
    k, high = proof.bounds
    n = len(proof.support)
    assert high == k+13
    stats = {}
    for s in (1, 0):
        vectors = tuple(proof.directions(s))
        for w in (k, high):
            energies = [0]*n
            for r in range(n):
                a = {-1: 1}
                for i, (x, bit) in enumerate(proof.support):
                    a[x] = int(((i-r) % n < w) == bit)
                for t, side in enumerate(proof.chains):
                    for j, (edges, prefix) in enumerate(side):
                        dest = (r+j+(0 if t else w)) % n
                        a.update({x: int(i == dest) for i, x in enumerate(edges)})
                        a.update({x: int(dest <= i) for i, x in enumerate(prefix, 1)})
                for i, v in enumerate(vectors):
                    energies[i] += sum(z*a[x] for x, z in v.items())**2
            stats[s, w] = energies
            assert set(energies) == {(w if s else n-w)-k}
        low, far = (k, high) if s else (high, k)
        assert all(14*a-b == -13 for a, b in zip(stats[s, low], stats[s, far], strict=True))


def complete(p, position, signs, bit):
    a = p.decorate(bit, signs, position)
    flow = {q: fit(p, q, a, set(), dict.fromkeys(p.edges, 0), (0, 0, 0)) for q in (3, 5)}
    return p.full(a, flow)


def growing(sign, k, erased):
    p = Injections(sign, k)
    # The candidate is tested independently of acquisition from the fields.
    ids = tuple(range(11, 11+2*(2*k+13), 2))
    tables = compressed(p.rows, 1-sign)
    proof = certify(tables, ids, k, p.L)
    assert proof is not None and proof.bounds == (k, k+13)
    assert proof.support == tuple((2*i-1, 1) for i in range(6, p.last))
    assert proof.errors == tuple(Fraction(p.nsites*(k+i), 2*(p.L+1)**2) for i in (1, 2))
    signed_extremes(proof)
    print("k, sign, rows, labels, compressed scopes, first, range, errors",
          k, sign, len(p.rows), p.L, len(tables), proof.chains[0][0][0][0],
          proof.bounds, proof.errors)
    # The signed upper and lower directions cannot be interchanged
    # individually, but complementing all sites exchanges both families.
    if k == 15 and sign == 0:
        dual = certify(tables, tuple((x, 0) for x in ids), k, p.L)
        assert dual.chains == proof.chains[::-1] and dual.errors == proof.errors[::-1]
        assert certify(tables, ids[:-1]+((ids[-1], 0),), k, p.L) is None
    w = k+13*sign
    x = [1]*w+[0]*(p.nsites-w)
    actual = complete(p, p.positions(x, {}), x, sign)
    assert actual[2] == sign and all(holds(c, actual) for c in p.rows)
    tables[(3,)] = {(sign,)}
    right = certify(tables, ids, k, p.L)
    assert right == proof
    del tables
    if not erased:
        return
    for s in (0, 1):
        x = [s]*(k-1)+[1-s]*(p.nsites-k+1)
        pos = {(s, i): max(0, i-1) for i in range(k)}
        pos.update({(1-s, i): k-1+i for i in range(k)})
        wrong = complete(p, pos, x, 1-sign)
        lost = p.exclude[s, 0, 1, 0]
        assert wrong[2] == 1-sign and [i for i, c in enumerate(p.rows) if not holds(c, wrong)] == [lost]
        # Replace the exclusion by duplicate padding to keep lengths and parity.
        rows = p.rows.copy()
        rows[lost] = rows[0]
        assert all(holds(c, wrong) and holds(c, actual) for c in rows)
        assert certify(compressed(rows, 1-sign), ids, k, p.L) is None
        print("Erased exclusion at row, wrong total", lost, 1+sum(x))


def field_interface():
    """A unit test of the interface, assuming the two numbered field rows."""
    ids = tuple(range(11, 37, 2))
    def spaces(w, reverse=None, omit=False):
        ans = {}
        for q in (3, 5):
            a = Space(q, ids)
            row = {(i,): -1 if q == reverse and i == ids[-1] else 1 for i in ids}
            if omit and q == 5:
                del row[ids[0],]
            a.add({**row, (): -w})
            ans[q] = a
        return ans

    assert intersect({}, 37, ids, spaces(14))[1] == ()
    assert intersect({}, 37, ids, spaces(13))[1] == (13,)
    assert intersect({}, 37, ids, spaces(14, reverse=5)) is None
    assert intersect({}, 37, ids, spaces(14, omit=True)) is None
    assert intersect({}, 37, ids[:-1]+ids[:1], spaces(14)) is None


def unguarded():
    for n in (13, 14):
        for sign in range(2):
            p = Demands(sign, spread=n)
            ids = tuple(range(11, 11+2*n, 2))
            for b in (0, 1):
                proof = certify({}, ids, 0, p.L)
                assert proof.bounds == (0, n)
                cages = Counter()
                for vals in product((0, 1), repeat=n):
                    total = sum(vals)+b+sign
                    for q in (3, 5, 15):
                        cages[q] += int(total % q == 0)
                if b != sign:
                    assert cages[15] == n-13
                    if n == 13:
                        assert cages[3] == 2730 and cages[5] == 1430
                    print("Unrestricted Boolean range, n, sign and wrong-pin counts", n, sign, cages)
                else:
                    assert cages[15]


if __name__ == "__main__":
    tiny()
    field_interface()
    unguarded()
    for sign in (0, 1):
        growing(sign, 15, True)
    growing(0, 30, False)
