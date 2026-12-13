"""Two positive mark choices with short lists and no spanning token."""
from collections import Counter
from itertools import combinations
from random import Random

from check_the_real_capacity_interval_on_both_token_injections import compressed
from check_shuffled_diagonal_supports_of_shared_demands import shuffled, pairs
from modular_transport_from_three_diagonal_bits import record
from numbered_token_components_across_distinct_demand_sites import orientations, recover as spanning
from shared_demand_sites_in_two_cubic_charge_graphs import Demands
from shuffled_diagonal_supports_of_shared_demands import from_pairs
from signs_and_capacities_from_overlapping_token_lists import align, recover
from two_injections_for_growing_cubic_charge_demands import Injections, fit, holds


class Ring(Demands):
    """Pool j chooses only its own or its successor's places."""
    def __init__(self, bit, r, seed=30071, split=False):
        assert r > 0
        rng = Random(seed)
        self.sizes = sizes = [15*r]+[15]*(2*r)
        self.size = k = sum(sizes)
        self.t = t = sizes[0]//4
        self.h = h = 2*((3*(t+3)+1)//2)
        self.nsites = n = 2*k+13
        self.sites = []
        j = 0
        for i, a in enumerate(sizes):
            self.sites.append(tuple(range(j, j+2*a+13*(i == 0))))
            j += len(self.sites[-1])
        assert j == n and 2*(n+2) <= h*h and 2*(2*t+6)**2 < h*h
        half = 32+4*k.bit_length()
        super().__init__(bit, h, half, t+4, spread=n)
        assert max(Counter(self.source[6+i][0][0] for i in self.sites[0]).values()) <= 4
        self.add_lists(rng, split, half)

    def add_lists(self, rng, split, half):
        sizes, n = self.sizes, self.nsites
        self.begin = len(self.rows)
        self.leaves, self.order, self.prefixes = {}, {}, {}
        self.exclusions = {}
        for p, a in enumerate(sizes):
            near = self.sites[p]
            if not split or p and p+1 < len(sizes):
                near += self.sites[(p+1) % len(sizes)]
            for s in (0, 1):
                for j in range(a):
                    tkn = (p, s, j)
                    order = tuple(rng.sample(near, len(near)))
                    leaf = {site: self.new(0) for site in order}
                    self.leaves[tkn], self.order[tkn] = leaf, order
                    x = leaf[order[0]]
                    pref = []
                    for site in order[1:-1]:
                        y = leaf[site]
                        z = self.new(0)
                        pref.append(z)
                        for row in ((x, y, -z), (-x, z, 3), (-y, z, 3), (-x, -y, 3)):
                            self.put(0, row)
                        x = z
                    self.prefixes[tkn] = pref
                    self.put(0, (x, leaf[order[-1]], 3))
                    self.put(0, (-x, -leaf[order[-1]], 3))
                    for i, val in leaf.items():
                        self.put(0, (-val, (6+i) if s else -(6+i), 3))
        for i in range(n):
            for s in (0, 1):
                for a, b in combinations((t for t in self.leaves if t[1] == s and i in self.leaves[t]), 2):
                    self.exclusions[i, a, b] = len(self.rows)
                    self.put(0, (-self.leaves[a][i], -self.leaves[b][i], 3))
        if (self.n+len(self.rows)) % 2 == 0:
            self.put(0, self.rows[0])
        self.L = 2*self.n+7*len(self.rows)
        self.m = ((64*self.L-1).bit_length()+1)//2*2
        assert self.m <= half and (self.n+len(self.rows)) % 2 == 1
        assert len(set(self.order.values())) == len(self.order)

    def choices(self, total, duplicate=None):
        # Keep every token local, even when it has two legal pools.
        x, pos = [], {}
        for p, sites in enumerate(self.sites):
            a = self.sizes[p]
            ones = a+(total-self.size if not p else 0)
            if p == 0 and duplicate == 0:
                local = [0]*(len(sites)-ones)+[1]*ones
            else:
                local = [1]*ones+[0]*(len(sites)-ones)
            x.extend(local)
            for s in (0, 1):
                places = [i for i in sites if x[i] == s]
                for j in range(a):
                    dest = max(j-1, 0) if not p and s == duplicate else j
                    pos[p, s, j] = places[dest]
        assert sum(x) == total
        return x, pos

    def decorate(self, beta, x, pos):
        ctrl = self.control(beta, x)
        for t, dest in pos.items():
            assert x[dest] == t[1]
            for i, leaf in self.leaves[t].items():
                ctrl[leaf] = int(i == dest)
            cut = self.order[t].index(dest)
            for j, u in enumerate(self.prefixes[t], 1):
                ctrl[u] = int(cut <= j)
        return ctrl

    def witness(self, drop=None):
        beta = self.k if drop is None else 1-self.k
        goal = self.size+(13*beta if drop is None else 14-15*drop)
        ctrl = self.decorate(beta, *self.choices(goal, drop))
        flows = {q: fit(self, q, ctrl, set(), dict.fromkeys(self.edges, 0), (0, 0, 0))
                 for q in (3, 5)}
        word = self.full(ctrl, flows)
        misses = [i for i, c in enumerate(self.rows) if not holds(c, word)]
        if drop is None:
            assert not misses
        else:
            assert misses == [self.exclusions[0, (0, drop, 0), (0, drop, 1)]]
        return goal, misses


def inputs(p, beta, seed):
    perm, stream = shuffled(p, beta, seed)
    classes = from_pairs(pairs(stream))
    print("Binary views", len(stream), [len(g) for g in classes.choices()], flush=True)
    del stream
    ids, = classes.choices()
    assert len(ids) == p.nsites
    tables = {}
    for s, g in compressed(p.rows, beta).items():
        record(tables, tuple(perm[i] for i in s), g)
    for a, b in classes.repeated:
        record(tables, (a[0], b[0]), ((1, 0), (0, 1)))
        for side in (a, b):
            for u in side[1:]:
                record(tables, (side[0], u), ((1, 1), (0, 0)))
    return tables, ids, (perm, classes.repeated)


def projected_fields(tables, ids, *, multiple=False):
    """Use the prior literal Latin elimination on the ternary exclusions only.

    The support and orientation have already been determined, without this call.
    Neither the graph nor the term signs are reconstructed from a generator.
    """
    from check_one_numbered_demand_support_by_two_independent_eliminations import reader, tell
    from itertools import product
    from shared_integer_from_numbered_cubic_tables import Space
    original, pins, alias = [], {}, []
    bits = tuple(product(range(2), repeat=3))
    for s, table in tables.items():
        if len(s) == 3:
            for values in bits:
                if values not in table:
                    original.append(tuple(sorted(-(i+1) if b else i+1
                                                 for i, b in zip(s, values))))
        elif len(s) == 2:
            i, j = s
            rev = int((0, 1) in table)
            assert table == {(0, rev), (1, 1-rev)}
            alias.append({(i,): 1, (j,): 2*rev-1, (): -rev})
        else:
            (v,), = table
            pins[s[0]+1] = v
    Random(21443).shuffle(original)
    eq, pad, _ = reader(original, multiple=multiple)
    known = tell(original, {**pins, **dict.fromkeys(pad, 0)})
    projected = {}
    for q, (row, _) in eq.items():
        sp = Space(q, ids)
        for a in alias:
            sp.add(a)
        for single in row if multiple else (row,):
            sp.add({() if j == -1 else (j-1,): b for j, b in single.items()})
        for i, b in known.items():
            sp.add({(i-1,): 1, (): -b})
        projected[q] = sp.on(ids)
    return projected


def field_test(tables, proof):
    from shared_integer_from_numbered_cubic_tables import totals
    from signed_directions_in_several_numbered_field_rows import verify
    ids = tuple(i for i, _ in proof.support)
    signs = tuple(2*b-1 for i, b in proof.support)
    projected = projected_fields(tables, ids)
    result = verify(projected, ids, signs)
    assert result is not None and set(result) == {3, 5}
    vals = totals(len(ids), result)
    retained = [x for x in vals if proof.bounds[0] <= x <= proof.bounds[1]]
    return (result[3][1], result[5][1]), vals, retained


def ring(bit, mark, compare=False):
    p = Ring(bit, 1)
    seed = 276373
    print("Ring", bit, mark, p.L, p.n, len(p.rows), "witnesses",
          p.witness(), p.witness(bit), flush=True)
    t, ids, check = inputs(p, mark, seed)
    stats = {}
    proof = recover(t, ids, p.L, stats)
    assert proof is not None
    print("Capacity", ids[:3], len(t), proof.bounds, proof.errors, stats, flush=True)
    if compare:
        print("No spanning row", flush=True)
        prior = {}
        assert not orientations(t, ids, prior)
        assert prior == dict(components=90, covering=0, distinct=0)
        assert spanning(t, proof.support, p.L, prior) is None
        assert prior['incident'] == 6180 and prior['conflicts'] == 210780
        print("Earlier test", prior, flush=True)
    residues, vals, retained = field_test(t, proof)
    # The following data and correspondence are an independent check.
    perm, groups = check
    inv = {u: j for j, u in enumerate(perm[:2*p.n])}
    order = []
    for a, b in groups:
        assert len(a) == len(b) == 31
        x, = [inv[u] for u in a if u in inv]
        y, = [inv[u] for u in b if u in inv]
        assert x ^ y == 1
        order.append((x//2+1-6, x%2))
    assert sorted(i for i, _ in order) == list(range(p.nsites))
    flip = int(order[0][1] == 0)
    want = tuple((u, b ^ flip) for u, (_, b) in zip(ids, order))
    assert proof.support == want
    ids_by_site = {i: j for j, (i, _) in enumerate(order)}
    for side, row in enumerate(proof.rows):
        actual = set(row)
        required = {tuple(sorted((ids_by_site[i], perm[2*u-1]) for i, u in leaves.items()))
                    for (_, s, _), leaves in p.leaves.items() if s == side ^ flip}
        assert actual == required
    offset = p.nsites+mark+bit if flip else -mark-bit
    assert residues == (offset % 3, offset % 5)
    assert proof.bounds == (45, 58)
    assert stats == dict(rows=90, islands=(103,), widths=(60, 73))
    assert retained == ([45+13*(flip ^ bit)] if mark == bit else [])
    print("Order, record labels, negative, residues, raw and retained totals",
          order[0], sum(i not in inv for i in ids), sum(1-b for _, b in want),
          residues, vals, retained, flush=True)


def one_banned_leaf():
    p = Injections(0, 15)
    for t, bits in p.edge_bits.items():
        p.put(0, (-bits[p.nsites-1-t[1]], 3, 4))
    p.L = 2*p.n+7*len(p.rows)
    assert p.m == ((64*p.L-1).bit_length()+1)//2*2
    idx = p.exclude[0, 0, 1, 0]
    x = [0]*14+[1]*29
    pos = {(0, j): max(0, j-1) for j in range(15)}
    pos.update({(1, j): 14+j+int(j == 14) for j in range(15)})
    ctrl = p.decorate(1, x, pos)
    word = p.full(ctrl, {q: fit(p, q, ctrl, set(), dict.fromkeys(p.edges, 0), (0, 0, 0))
                        for q in (3, 5)})
    assert [i for i, c in enumerate(p.rows) if not holds(c, word)] == [idx]
    ids = tuple(2*j-1 for j in range(6, p.last))
    tables = compressed(p.rows, 1)
    stats = {}
    assert not orientations(tables, ids, stats)
    assert spanning(tables, ids, p.L, stats) is None
    assert (stats['components'], stats['conflicts'], stats['covering']) == (30, 25830, 0)
    answer = recover(tables, ids, p.L, stats)
    assert answer.bounds == (15, 28)
    assert stats['widths'] == (42,)
    print("Single omissions", len(p.rows), p.L, stats, answer.bounds, flush=True)
    p.rows[idx] = p.rows[0]
    assert all(holds(c, word) for c in p.rows)
    stats = {}
    assert recover(compressed(p.rows, 1), ids, p.L, stats) is None
    assert stats == dict(rows=30, widths=(42,), islands=(43,), failure="column exclusion")
    print("Erased exclusion", idx, sum(x), stats, flush=True)


def split_control():
    p = Ring(0, 1, split=True)
    ids = tuple(2*j-1 for j in range(6, p.last))
    stats = {}
    assert recover(compressed(p.rows, 1), ids, p.L, stats) is None
    assert stats["islands"] == (43, 60)
    # The relative signs are free in the token-only graph.
    constraints = [tuple((i, s) for i in group) for (_, s, _), group in p.order.items()]
    islands = align(len(ids), constraints)
    assert tuple(map(len, islands)) == (43, 60)
    for k in range(4):
        signs = {i: val ^ (k >> j & 1) for j, group in enumerate(islands) for i, val in group}
        assert all(len({signs[i] ^ bit for i, bit in row}) == 1 for row in constraints)
    assert not align(3, [((0, 1), (1, 1)), ((1, 0), (2, 0)), ((2, 0), (0, 1))])
    print("Two independent signs before field comparisons", p.L, stats, flush=True)


def adaptive(bit):
    """Use the provisional word for a star, a cross-pool exclusion and a prefix."""
    p = Ring(bit, 1)
    b = 1-p.k
    x, pos = p.choices(p.size+6)
    base = p.decorate(b, x, pos)
    root = (1, 0, 0)
    q0 = 3 if bit == 0 else 5
    star = (0, 0, 0)
    fixed = {3: set(), 5: set()}
    probe = (0, q0 % 2, 3)
    touched = {(0, 0, 2), (2, 0, 0), probe}
    cross = p.exclusions[3, (0, 0, 2), (2, 0, 0)]
    prefix = next(j for j, row in enumerate(p.rows) if p.prefixes[probe][0] in map(abs, row))
    old = {}
    for q in fixed:
        flow = fit(p, q, base, set(), dict.fromkeys(p.edges, 0), star)
        old[q] = fit(p, q, base, set(), flow, root)
    word = p.full(base, old)
    fixed[q0].add(star)
    retain = p.view(q0, star, base[1], [old[q0][e] for e in p.inc[star]])
    for row in (cross, prefix):
        assert holds(p.rows[row], word)
        retain.update({abs(j): word[abs(j)] for j in p.rows[row]})
    reserved = {i for i in p.sites[0] if p.source[6+i][0][0] == 0}
    reserved.update(pos[t] for t in touched)
    reserved &= set(p.sites[0])
    assert len(reserved) <= 4*p.t
    for q in (3, 5):
        target = p.sizes[0]+q-1
        needed = target-sum(x[i] for i in reserved)
        free = sorted(set(p.sites[0])-reserved)
        y = list(x)
        for i, j in enumerate(free):
            y[j] = int(i < needed)
        frozen = {t: pos[t] for t in pos if t[0] != 0 or t in touched}
        for s in (0, 1):
            unused = [j for j in p.sites[0] if y[j] == s and j not in frozen.values()]
            for j in range(p.sizes[0]):
                if (0, s, j) not in frozen:
                    frozen[0, s, j] = unused.pop()
        ctrl = p.decorate(b, y, frozen)
        flows = {a: fit(p, a, ctrl, fixed[a], old[a], root) for a in (3, 5)}
        alt = p.full(ctrl, flows)
        assert sum(y) == p.size+q-1 and retain.items() <= alt.items()
        assert [p.where[i] for i, c in enumerate(p.rows) if not holds(c, alt)] == [(8-q, root)]
    print("Transcript", bit, len(reserved), "slots", len(retain), "frozen bits", flush=True)



if __name__ == "__main__":
    one_banned_leaf()
    split_control()
    for bit in (0, 1):
        adaptive(bit)
        for mark in (0, 1):
            ring(bit, mark, compare=(bit == 0 and mark == 1))
