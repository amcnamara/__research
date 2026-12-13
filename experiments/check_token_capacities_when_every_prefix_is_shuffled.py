"""Hide the stride and all the internal orders, then price both sign injections."""
from itertools import product
from random import Random

from check_the_real_capacity_interval_on_both_token_injections import compressed
from modular_transport_from_three_diagonal_bits import record
from numbered_token_components_across_distinct_demand_sites import recover, orientations as propose
from two_injections_for_growing_cubic_charge_demands import Injections, fit, holds
from two_real_capacities_on_numbered_token_rows import certify


def shuffled(p, seed, erase=None, aliases=False):
    rng = Random(seed)
    # Change the leaf order inside each private chain independently.
    order = {}
    old = {}
    for key, bits in p.edge_bits.items():
        seq = tuple(rng.sample(bits, len(bits)))
        order[key] = seq
        old.update(zip(bits, seq, strict=True))
    assert len(set(tuple(p.edge_bits[k].index(a) for a in v)
                   for k, v in order.items())) == 2*p.size
    public = set(p.exclude.values()) | set(p.links.values())
    flip = set(range(6, p.last, 3))
    rows = []
    for j, row in enumerate(p.rows):
        if j == erase:
            row = p.rows[0]
        change = j >= p.begin and j not in public and j != erase
        def rename(x):
            b = old.get(abs(x), abs(x)) if change else abs(x)
            return -b if (x < 0) ^ (b in flip) else b
        rows.append(tuple(rename(x) for x in row))

    t = compressed(rows, 1-p.k)
    # Expose original record-to-bit conflicts on entire selected blocks.
    # Include impossible padded records and the mixed unused-token record.
    added = 0
    if aliases:
        for i in sorted(p.links[key, j] for key in p.edge_bits for j in (0, 1, 2)):
            lo = 2*p.n+7*i
            scope = sorted(map(abs, rows[i]))
            for bits in product((0, 1), repeat=3):
                if not holds(rows[i], dict(zip(scope, bits))):
                    continue
                for a, x in zip(scope, bits):
                    record(t, (lo, 2*a-1), [(0, 0), (0, 1), (1, x)])
                lo += 1
                added += 1
            assert lo == 2*p.n+7*(i+1)
    perm = list(range(p.L))
    rng.shuffle(perm)
    tags = {j: perm[2*j-1] for j in range(1, p.n+1)}
    ids = tuple((tags[j], int(j not in flip)) for j in range(6, p.last))
    ids = tuple(rng.sample(ids, len(ids)))
    out = {}
    for scope in rng.sample(list(t), len(t)):
        record(out, tuple(perm[j] for j in scope), t[scope])
    return out, ids, (tags, order, rows, flip, added)


def witnesses(p, evidence, drop):
    _, order, rows, flip, _ = evidence
    k = p.size
    if drop is None:
        beta = p.k
        weight = k+13*beta
        x = [1]*weight+[0]*(p.nsites-weight)
        pos = p.positions(x, {})
    else:
        beta = 1-p.k
        x = [drop]*(k-1)+[1-drop]*(p.nsites-k+1)
        pos = {(drop, i): max(0, i-1) for i in range(k)}
        pos.update({(1-drop, i): k-1+i for i in range(k)})
    raw = p.decorate(beta, x, pos)
    flows = {q: fit(p, q, raw, set(), dict.fromkeys(p.edges, 0), (0, 0, 0)) for q in (3, 5)}
    truth = p.full(raw, flows)
    for t, seq in order.items():
        for j, b in enumerate(p.prefix_bits[t], 1):
            truth[b] = sum(truth[u] for u in seq[:j+1])
    for i in flip:
        truth[i] ^= 1
    assert truth[2] == beta and all(holds(row, truth) for row in rows)
    return sum(x)


def anonymous(t, labels, p):
    info = {}
    got = propose(t, labels, info)
    assert info == dict(components=2*p.size, covering=2*p.size, distinct=1)
    ans, = got
    assert tuple(x for x, _ in ans) == tuple(labels) and ans[0][1] == 1
    return ans


def replay(p, seed, drop=None, aliases=False):
    idx = None if drop is None else p.exclude[drop, 0, 1, 0]
    t, ids, witness = shuffled(p, seed, idx, aliases)
    if drop is None:
        assert certify(t, ids, p.size, p.L) is None
    # Remove the polarities entirely for the second pass.
    signs = anonymous(t, [i for i, _ in ids], p)
    assert signs == tuple((i, b ^ (1-ids[0][1])) for i, b in ids)
    stats = {}
    answer = recover(t, ids, p.L, stats)
    # Test-only matching of the discovered leaf lists to the original keys.
    tags, _, rows, _, added = witness
    w = witnesses(p, witness, drop)
    print("k, fixed sign, erased sign, extra records, scopes, layout stats, witness weight",
          p.size, p.k, drop, added, len(t), stats, w, flush=True)
    n, k = p.nsites, p.size
    if drop is not None:
        assert answer is None and stats['failure'] == 'column exclusion'
        assert w == (k-1 if drop else k+14)
        return
    assert answer is not None and answer.bounds == (k, n-k)
    assert answer.support == ids and stats['counts'] == (k, k)
    place = {tags[j]: j-6 for j in range(6, p.last)}
    for s in (0, 1):
        expected = {tuple(tags[p.edge_bits[s, j][place[u]]] for u, _ in ids) for j in range(k)}
        assert {x for x, _ in answer.chains[s]} == expected
    if not aliases:
        assert stats['candidates'] == stats['incident'] == 2*k*n
        assert stats['conflicts'] == k*n*(n-1)
    else:
        assert stats['candidates'] > stats['incident'] > 2*k*n
        assert stats['conflicts'] > k*n*(n-1)
    assert len(rows) == len(p.rows)
    print("Range and two errors", answer.bounds, answer.errors, flush=True)


def unlocated(p):
    """Use the untyped support entry and keep its pair consequences."""
    from check_shuffled_diagonal_supports_of_shared_demands import run

    ids, groups, perm, orientations = run(p, 1-p.k, 276373)
    # The ticket supplies the field orientation for each returned name.
    # For this fixture take those orientations from the test-only verifier.
    support = tuple((i, b) for i, (_, b) in zip(ids, orientations, strict=True))
    t = {}
    for s, g in compressed(p.rows, 1-p.k).items():
        record(t, tuple(perm[i] for i in s), g)
    for a, b in groups:
        record(t, (a[0], b[0]), ((1, 0), (0, 1)))
        for side in (a, b):
            for u in side[1:]:
                record(t, (side[0], u), ((1, 1), (0, 0)))
    proposed = anonymous(t, ids, p)
    stats = {}
    ans = recover(t, proposed, p.L, stats)
    assert proposed == tuple((i, 1-b) for i, b in support)
    assert sum(b for _, b in proposed) == 24
    assert sum(x not in set(perm[:2*p.n]) for x in ids) == 41
    assert support[0][1] == 0
    # Compare with the established two signed field equations, here
    # entered as a test oracle on raw labels. 8fa4a090 uses this offset.
    from shared_integer_from_numbered_cubic_tables import orient
    for beta in (0, 1):
        raw = {x: (2*b-1) for x, b in support}
        offset = beta+p.k+sum(1-b for _, b in support)
        for q in (3, 5):
            term = {(i,): a % q for i, a in raw.items()}
            term[()] = offset % q
            signs, residue = orient(term, ids, q)
            assert signs == tuple(2*b-1 for _, b in proposed)
            assert residue == (p.nsites+beta+p.k) % q
    print("Anonymous sign count, negative terms, reversed wrong offset", len(proposed),
          sum(1-b for _, b in proposed), p.nsites+1)
    assert ans is not None and ans.bounds == (p.size, p.size+13)
    print("Other reader, inferred signs, interval", ids[:3], len(t), stats, ans.bounds, flush=True)


if __name__ == "__main__":
    for bit in (0, 1):
        sample = Injections(bit)
        replay(sample, 8301+bit, aliases=bool(bit))
        replay(sample, 8301+bit, drop=bit, aliases=bool(bit))
    unlocated(Injections(0))
