"""Check all local linear forms after announcing a complete site reading.

Each permissible sink row gives one affine lift of the same pinned
kernel. Group linear views by their normalized restriction to it.
Check their offsets at every available sink and price the exceptional
encoder rows independently, with five actual free segments.
"""
from collections import defaultdict
from itertools import product

import numpy as np

from shared_demand_sites_in_two_cubic_charge_graphs import Demands, FrozenForest
from normalized_cubic_slices_on_a_signed_three_sat_input import direction
from check_all_numbered_layouts_for_the_moving_charge import mul
from check_protected_offsets_by_full_binary_prism_tensors import residue


def conditional(p, q):
    edges = {e: j for j, e in enumerate(p.edges)}
    verts = {v: j for j, v in enumerate(p.inc)}
    seed = p.control(1-p.k, [1]+[0]*12)
    pin = p.source[6][0]
    inc = np.array([[edges[e] for e in p.inc[v]] for v in verts])
    div = np.zeros((len(verts), len(edges)), dtype=np.int64)
    for v, j in verts.items():
        div[j, inc[j]] = [direction(v, e) for e in p.inc[v]]
    target = np.array([seed.get(p.pin.get(v), 0) for v in verts], dtype=np.int64)
    assert target[verts[pin]] == 1 and target.sum() == 2

    # Invert the tree incidences on every free edge and on all lifts.
    tree = FrozenForest(p, pin)
    frozen = set(p.inc[pin])
    free = sorted(set(edges)-frozen-{e for _, _, e, _ in tree.links})
    rows = [r for r in range(10) if r != pin[0]]
    d = len(free)
    assert d == 99
    flow = np.zeros((len(edges), d+len(rows)), dtype=np.int64)
    flow[[edges[e] for e in free], :d] = np.eye(d, dtype=np.int64)
    flow[inc[verts[pin]], d:] = np.array([1, 2, -2])[:, None] % q
    need = np.zeros((len(verts), d+len(rows)), dtype=np.int64)
    for j, r in enumerate(rows, start=d):
        need[:, j] = target
        need[verts[r, 0, 0], j] -= 2
    left = need-div@flow
    for u, v, e, s in reversed(tree.links):
        flow[edges[e]] = (s*left[verts[v]]) % q
        left[verts[u]] += left[verts[v]]
    assert np.all((div@flow-need) % q == 0)
    assert not flow[inc[verts[pin]], :d].any()

    # Formula for reconstructing every local point from all scalar tests.
    forms = np.array(list(product(range(q), repeat=3)), dtype=np.int64)
    pair = forms@forms.T % q
    assert np.all((pair == 0).sum(axis=1) ==
                  np.where(np.any(forms, axis=1), q**2, q**3))
    simplex = q*np.eye(q, dtype=np.int64)-1
    assert np.array_equal(simplex@simplex.T, q*simplex)
    groups = defaultdict(list)
    for v, i in verts.items():
        projected = (forms@flow[inc[i]]) % q
        for f in projected:
            nz = np.flatnonzero(f[:d])
            if nz.size == 0:
                ok = [f[d+j] for j, r in enumerate(rows) if r != v[0]]
                assert len(set(ok)) == 1
                continue
            a = f*pow(int(f[nz[0]]), -1, q) % q
            groups[a[:d].tobytes()].append((v, a[d:]))
    tested, cross, far = 0, 0, 0
    for elements in groups.values():
        # Align each form with one representative using a row avoiding
        # both owners. A different representative can require a new row.
        v, ref = elements[0]
        shifts = []
        for w, own in elements:
            r = next(j for j, a in enumerate(rows) if a not in (v[0], w[0]))
            shifts.append((own[r]-ref[r]) % q)
        for j, row in enumerate(rows):
            active = [(w, (own[j]-z) % q)
                      for (w, own), z in zip(elements, shifts, strict=True) if w[0] != row]
            assert len({x for w, x in active}) <= 1
            tested += len(active)**2
        owners = {w for w, _ in elements}
        cross += len(owners) > 1
        far += any(u != w and w not in p.adj[u].values() for w in owners for u in owners)
    assert far > 0
    print("pinned mark, q, directions, classes spanning owners, nonadjacent, comparisons",
          1-p.k, q, len(groups), cross, far, tested)


def field(p):
    m = p.m
    q = 1 << m
    # Verify irreducibility directly by small-factor division.
    mod = next(x for x in range(q+1, 2*q, 2)
               if all(residue(x, y) for y in range(2, 2 << (m//2))))

    def power(x, n):
        z = 1
        while n:
            if n & 1:
                z = mul(z, x, mod)
            x = mul(x, x, mod)
            n >>= 1
        return z

    alpha = next(x for x in range(2, q)
                 if all(power(x, (q-1)//r) != 1 for r in (3, 5, 7, 13, 17, 241)))
    assert (q-1) == 3*3*5*7*13*17*241 and m == 24
    names = p.labels()
    ranks = {}
    for seg in p.frees:
        offsets = []
        for d, j in seg:
            a, b = 2*d-2, 2*p.n+7*j
            for bit in (0, 1):
                assert names[a+bit] == {d: bit}
                assert names[b+bit] == {3: 0, 4: 0, d: bit}
            offsets.append((a, b))
        assert len(offsets) == 4*m
        for degree in (2, 3, 4, 6, 8, 12, 24):
            u = power(alpha, (q-1)//((1 << degree)-1))
            piv = {}
            for a, b in offsets:
                v = mul(1 ^ u, power(u, a) ^ power(u, b), mod)
                while v:
                    i = v.bit_length()
                    if i not in piv:
                        piv[i] = v
                        break
                    v ^= piv[i]
            assert len(piv) == degree
            ranks[degree] = len(piv)
    # At the wrong mark the first label b=0 is active iff k=1.
    assert names[0] == {1: 0} and (p.n+len(p.rows)) % 2
    rejected = (1+p.k)*q//2
    print("modulus, generator, free ranks, exceptional count",
          mod, alpha, ranks, rejected)


if __name__ == '__main__':
    for bit in (0, 1):
        example = Demands(bit)
        for order in (3, 5):
            conditional(example, order)
        field(example)
