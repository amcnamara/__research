"""Compare the reduced affine trial to all parameter assignments, keeping every equal-value trigger."""
from functools import reduce
from itertools import combinations, combinations_with_replacement, product
from collections import Counter
from operator import and_
from random import Random

from diagonal_columns_and_zero_products_in_one_numbered_layout import extract, tests
from check_protected_offsets_by_full_binary_prism_tensors import gate_space, Space
from check_one_numbered_demand_support_by_two_independent_eliminations import reader, tell, extend
from shared_demand_sites_in_two_cubic_charge_graphs import Demands
from two_positive_pair_passes_on_a_numbered_conflict_graph import add_conflicts


def compare(forms, edges, marker, pin):
    # Each bit position stands for an entire affine-parameter word.
    size = 1 << (max([marker, *forms]).bit_length() - 1)
    universe = (1 << size) - 1

    def vector(f):
        return sum((((2*i+1) & f).bit_count() & 1) << i for i in range(size))

    obs = [vector(f) for f in forms]
    start = universe ^ vector(marker ^ pin)
    legal = start
    for i, j in edges:
        legal &= ~(obs[i] & obs[j])
    # Take equality/complements of the full truth tables before any pins.

    def trigger(x):
        survive = x
        for i, j in edges:
            if obs[i] == x:
                survive &= ~obs[j]
            if obs[j] == x:
                survive &= ~obs[i]
        return survive
    allowed = [(trigger(universe ^ x), trigger(x)) for x in obs]
    expected = {}
    ntests = excess = 0
    pool = start
    rounds = 0
    while True:
        nxt = pool
        rounds += 1
        for d in range(1, 4):
            for key in combinations(range(len(obs)), d):
                ok = []
                for bits in product(range(2), repeat=d):
                    block = reduce(and_, (allowed[i][b] for i, b in zip(key, bits)), pool)
                    real = reduce(and_, (obs[i] if b else universe ^ obs[i]
                                  for i, b in zip(key, bits)), legal)
                    assert real & ~block == 0
                    if block:
                        ok.append(bits)
                        excess += int(not real)
                    ntests += 1
                if not ok:
                    assert not legal and tests(forms, edges, marker, pin) is None
                    return None, 0, ntests, excess, rounds
                for i, col in zip(key, zip(*ok)):
                    if min(col) == max(col):
                        nxt &= allowed[i][col[0]]
                expected[key] = ok
        if pool == nxt:
            break
        pool = nxt
    assert tests(forms, edges, marker, pin) == expected
    return expected, legal.bit_count(), ntests, excess, rounds


def clause_code(misses, seed):
    rows = [tuple(-(i+1) if m >> i & 1 else i+1 for i in range(3)) for m in misses]
    g, c = gate_space(rows)
    space = Space(g, c, 3)
    rng = Random(seed)
    e = [x for x in space.basis if (x & space.mu).bit_count() & 1]
    origin = e[0]
    vectors = [x ^ (origin if (x & space.mu).bit_count() & 1 else 0)
               for x in space.basis if x != origin]
    for _ in range(50):
        if vectors:
            origin ^= rng.choice(vectors)
        if len(vectors) > 1:
            i, j = rng.sample(range(len(vectors)), 2)
            vectors[i] ^= vectors[j]
    perm = list(range(space.n))
    rng.shuffle(perm)
    tensor = {triple: sum((int(bool(space(*(perm[i] for i in triple)) & x)) << j)
                          for j, x in enumerate([origin]+vectors))
              for triple in combinations_with_replacement(range(space.n), 3)}
    forms, zeros = extract(tensor)
    assert len(vectors) == 8-len(set(misses))
    # Ground-truth support of each label. Inverse names are used only for scoring.
    legal = set(range(8)) - set(misses)
    support = [{z for z in legal if z >> i & 1 == b} for i in range(3) for b in (0, 1)]
    for m in misses:
        for a in product((0, 1), repeat=3):
            w = sum(b << i for i, b in enumerate(a))
            if w != m:
                support.append(legal & {w})
    names = [support[i] for i in perm]
    assert zeros == [(i, j) for i, j in combinations(range(space.n), 2) if not names[i] & names[j]]
    return forms, zeros, perm, names


def pair(i, j):
    return tuple(sorted((i, j)))


def erased(copies, miss, seed):
    forms, zeros, perm, names = clause_code([miss]*copies, seed)
    given = [perm.index(2*i+(miss >> i & 1)) for i in range(3)]
    source = {i for i, a in enumerate(perm) if a >= 6 and next(iter(names[i])) ^ miss in (1, 2, 3)}
    erased = [e for e in zeros if source.intersection(e) and set(given).intersection(e)]
    assert len(erased) == 4*copies and len(source) == 3*copies
    # Probe only zeros. Every necessary trigger is on a complementary label.
    key = tuple(sorted(perm.index(2*i+((miss >> i & 1) ^ 1)) for i in range(3)))
    ntests = 0
    chosen = {pair(i, j) for i, j in combinations(source, 2)} & set(zeros)
    assert len(chosen) == 3*copies**2
    for pin in (0, 1):
        for lost in [set(), set(erased[:-1]), set(erased), chosen | set(erased)]:
            t, n, c, x, r = compare(forms, set(zeros)-lost, forms[given[2]], pin)
            ntests += c
            assert ((0, 0, 0) in t[key]) == (pin == 1 and len(lost) >= 4*copies)
            if not lost:
                assert x == 0
            # Each diagonal assignment has two parameter lifts.
            assert n == 2*(4-pin + int(pin and bool(chosen <= lost)))
            if lost == set(erased) and pin:
                assert x > 0 and r == 2
    return ntests


def all_splits(miss):
    forms, zeros, perm, names = clause_code([miss], 210+miss)
    ids = [perm.index(i) for i in range(6, 13)]
    links = {pair(i, j) for i, j in combinations(ids, 2)}
    pairs = {e for e in zeros if len(set(e) & set(ids)) == 1}
    assert len(links) == len(pairs) == 21
    chosen = [perm.index(2*i+((miss >> i & 1) ^ 1)) for i in range(3)]
    key = tuple(sorted(chosen))
    for tri in combinations(ids, 3):
        sub = {pair(i, j) for i, j in combinations(ids, 2) if (i in tri) == (j in tri)}
        assert len(sub) == 9 and sub <= links
        first = set(add_conflicts(forms, sub))
        assert links <= first and not pairs <= first
        assert add_conflicts(forms, first) == zeros
    # A maximum matching of omitted edges permits one pass.
    spare = {pair(i, j) for i, j in zip(ids[::2], ids[1::2])}
    assert add_conflicts(forms, links-spare) == zeros
    # Check the first possible adverse pattern for both thresholds.
    for tri in combinations(ids, 3):
        hole = {pair(i, j) for i, j in combinations(tri, 2)}
        assert set(add_conflicts(forms, links-hole)).isdisjoint(hole)
        for i in tri:
            assert not pairs <= set(add_conflicts(forms, links-{e for e in hole if i in e}))
    before, n, c, x, _ = compare(forms, sub, 0, 0)
    assert (0, 0, 0) in before[key] and n == 14 and x > 0
    after, n, d, x, _ = compare(forms, set(zeros), 0, 0)
    assert (0, 0, 0) not in after[key] and n == 14 and x == 0
    # Recover each forbidden corner from the final trial on one named label per pair.
    signed = [perm.index(2*i+1) for i in range(3)]

    def admits(code):
        assignment = {signed[i]: code >> i & 1 for i in range(3)}
        return tuple(assignment[t] for t in sorted(signed)) in after[tuple(sorted(signed))]
    missing, = [w for w in range(8) if not admits(w)]
    assert missing == miss
    return missing, c+d


def pads():
    forms, zeros, perm, names = clause_code([1, 2, 3, 4, 5, 6, 7, 1], 947)
    assert len(forms) == 62 and set(forms) == {0, 1}
    # A form and its complement have many aliases. The fast sparse parser
    # requires a unique opposite, which is unavailable on this projection.
    assert max(Counter(forms).values()) > 50
    keep = []
    for i in range(6, 62, 7):
        keep.extend(pair(perm.index(j), perm.index(k)) for j, k in combinations(range(i, i+7), 2)
                    if (j < i+3) == (k < i+3))
    assert len(keep) == 72
    assert add_conflicts(forms, add_conflicts(forms, keep)) == zeros
    good, n, c, x, _ = compare(forms, keep, forms[perm.index(1)], 0)
    assert good and not x and n == 1
    assert tests(forms, keep, forms[perm.index(1)], 1) is None
    print("duplicated pad", len(forms), len(zeros), c, Counter(forms))


def aliases():
    """A conflict attached only to an equal copy must still fire."""
    forms, zeros, perm, names = clause_code([0], 307)
    literals = [perm.index(2*i) for i in range(3)]
    copies = [len(forms)+i for i in range(2)]
    forms.extend(forms[j] for j in literals[:2])
    rec = set(perm.index(i) for i in range(6, 13))
    move = dict(zip(literals, copies))
    actual = [(move.get(i, i), move.get(j, j)) if i in rec or j in rec else (i, j)
              for i, j in zeros]
    wrong = [e for e in actual if set(e).isdisjoint(copies)]
    key = tuple(sorted(perm.index(2*i+1) for i in range(3)))
    c = 0
    for pin in (0, 1):
        for e, bad in ((actual, False), (wrong, True)):
            t, n, count, _, _ = compare(forms, e, forms[literals[2]], pin)
            c += count
            assert ((0, 0, 0) in t[key]) == (bad and bool(pin))
            assert n == 2*(4-pin)
    print("alias-only edges", len(actual)-len(wrong), "trials", c)


def demand(n, sign, local):
    # A check using the locations of literal and record blocks to instantiate
    # the local certificates. No claim of printing the long field matrices.
    p = Demands(sign) if n == 13 else Demands(sign, spread=n)
    names = p.labels()
    perm = list(range(1, p.L+1))
    rng = Random(3501+n+sign)
    rng.shuffle(perm)
    assert len(names) == p.L
    pos = {i: perm[2*i-1] for i in range(1, p.n+1)}
    signed = []
    edges = 0
    for j in range(2*p.n, p.L, 7):
        block = names[j:j+7]
        support = sorted(block[0])
        assert len(support) == 3 and all(sorted(w) == support for w in block)
        # The first three in the new order are the small clique.
        ordered = sorted(range(j, j+7), key=perm.__getitem__)
        seeds = [pair(perm[i], perm[h]) for half in (ordered[:3], ordered[3:])
                 for i, h in combinations(half, 2)]
        assert len(seeds) == 9
        edges += len(seeds)
        free = {sum(w[i] << r for r, i in enumerate(support)) for w in block}
        missing, = set(range(8))-free
        # Each case certified on all 35 splits, independently of label order.
        z = local[missing]
        signed.append(tuple(sorted((-1 if z >> r & 1 else 1)*pos[i] for r, i in enumerate(support))))
    rng.shuffle(signed)
    expected = Counter(tuple(sorted(pos[abs(x)]*(1 if x > 0 else -1) for x in row)) for row in p.rows)
    assert Counter(signed) == expected
    basis, pad, values = reader(signed)
    residues = {q: r for q, (r, _) in basis.items()}
    for pin in range(2):
        forced = tell(signed, {pos[2]: pin, **dict.fromkeys(pad, 0)})
        support = set(residues[3])-forced.keys()
        assert support == set(residues[5])-forced.keys() and len(support) == n
        counts = Counter()
        for bits in product((0, 1), repeat=n):
            assignment = {**forced, **dict(zip(sorted(support), bits))}
            ok = [q for q, e in residues.items() if sum(v*assignment[i] for i, v in e.items()) % q == 0]
            counts.update(ok)
            if len(ok) == 2:
                counts[15] += 1
                if pin != sign:
                    assert n == sum(bits) == 14
                word = extend(signed, basis, values, assignment)
                assert all(sum(all(word[pos[k]] == v for k, v in w.items()) for w in names[j:j+7]) == 1
                           for j in range(2*p.n, p.L, 7))
        actual = tuple(counts[t] for t in (3, 5, 15))
        if n == 13:
            assert actual == ((2731, 1574, 1) if pin == sign else (2730, 1430, 0))
        else:
            assert actual == ((5462, 3381, 14) if pin and sign else (5461, 3004, 1))
        print("signed local certificates", n, sign, pin, edges, actual)


if __name__ == "__main__":
    results = [all_splits(m) for m in range(8)]
    total = sum(c for _, c in results)
    total += sum(erased(1, m, 1952+m) for m in range(8))
    total += erased(2, 3, 5811)
    print("single and repeated clauses", total, "checks, 280 nine-edge certificates")
    pads()
    aliases()
    for n, sign in product((13, 14), range(2)):
        demand(n, sign, [m for m, _ in results])
