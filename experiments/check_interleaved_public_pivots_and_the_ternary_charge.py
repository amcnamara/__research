"""Interleaved signed-clause tests for a public first pair, without a known witness."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from random import Random

from local_prime_equations_for_a_first_public_prism_pair import (
    affine_step, pins, read, reduce_rows,
)
from normalized_cubic_slices_on_a_signed_three_sat_input import Program, Pseudo
from compressed_public_address_on_a_verified_sat_assignment import (
    Field, Selector, proposal,
)
from sparse_public_pivots_for_a_first_verified_prism_pair import chart


class Charge:
    """A K_n trit flow per cell. Connect cells by actual signed tests on a shared bit."""
    def __init__(self, size, k, links=(), *, negative=False):
        self.size, self.k = size, k
        self.owner = [None]
        self.rows, self.local, self.where = [], [], []
        self.true = {}
        self.switch, self.trits = [], []
        f, g, h = (self.bit(None, 0) for _ in range(3))
        for mask in range(1, 8):
            self.add(None, tuple(-i if mask >> (i-1) & 1 else i for i in (f, g, h)))
        for j in range(k):
            self.cell(j)
        for i, j in links:
            assert 0 <= i < j < k
            t = self.bit(None, 1)
            for a in (i, j):
                self.add(a, (self.switch[a], t, f))
                self.add(a, (self.switch[a], -t, self.trits[a][0][0]))
        if negative:
            self.add(0, (self.switch[0], f, g))
        assert len(set(tuple(sorted(row)) for row in self.rows)) == len(self.rows)
        ok = all(any(self.true[abs(x)] == int(x > 0) for x in r) for r in self.rows)
        assert ok != negative

    def bit(self, key, value):
        i = len(self.owner)
        self.owner.append(key)
        self.true[i] = value
        return i

    def add(self, key, row, site=0):
        assert len(row) == len(set(map(abs, row))) == 3
        self.rows.append(tuple(row))
        self.local.append(key)
        self.where.append(site)

    def cell(self, key):
        n = self.size
        ports = tuple(combinations(range(n), 2))
        b = self.bit(key, 0)
        self.switch.append(b)
        zero = 1
        carriers = []
        self.trits.append(carriers)

        def trit(v):
            names = tuple(self.bit(key, int(r == 0)) for r in range(3))
            carriers.append(names)
            self.add(key, names, v)
            for x, y in combinations(names, 2):
                self.add(key, (-x, -y, zero), v)
            return names

        def check(v, x, a, y, h, z, c):
            for i, j, r in product(range(3), repeat=3):
                if (a*i + h*j + c*r) % 3:
                    self.add(key, (-x[i], -y[j], -z[r]), v)

        edges = {e: trit(e[0]) for e in ports}
        shift = trit(0)
        for (v, _), block in edges.items():
            self.add(key, (b, block[0], zero), v)
        for i, x in enumerate(edges[0, 1]):
            self.add(key, (b, -x, shift[i]))
            self.add(key, (-b, -x, shift[(i-1) % 3]))
        for v in range(n):
            chain = [(shift if v == 0 and e == (0, 1) else block,
                      1 if e[0] == v else -1)
                     for e, block in edges.items() if v in e]
            x, a = chain[0]
            for y, h in chain[1:-2]:
                new = trit(v)
                check(v, x, a, y, h, new, -1)
                x, a = new, 1
            check(v, x, a, *chain[-2], *chain[-1])

    def scramble(self, seed):
        rnd = Random(seed)
        names = list(self.true)
        rnd.shuffle(names)
        mapping = {i: j*rnd.choice((1, -1)) for i, j in zip(self.true, names)}
        def sign(x):
            return mapping[abs(x)]*(1 if x > 0 else -1)
        rows = [tuple(rnd.sample(list(map(sign, row)), 3)) for row in self.rows]
        rnd.shuffle(rows)
        return tuple(rows), {abs(sign(i)): val ^ int(sign(i) < 0) for i, val in self.true.items()}


def first_hits():
    from z3 import Bool, Not, Or, Solver, sat, unsat
    both = []
    for tag in (0, 1):
        p = Program(tag)
        z = read(p.rows)
        assert z == p.genuine([]) and read(p.rows, prime=2) is None
        wires = [None]+[Bool(str(i)) for i in range(1, p.n+1)]
        solver = Solver()
        for row in p.rows:
            solver.add(Or([wires[a] if a > 0 else Not(wires[-a]) for a in row]))
        assert solver.check() == sat
        solver.add(Or([wires[i] != bool(v) for i, v in z.items()]))
        assert solver.check() == unsat
        tab = Pseudo(p, 1-tag)
        labels = tab.names
        owner = [p.owner[i] for i in range(1, p.n+1) for _ in range(2)]
        owner += [k for k in p.where for _ in range(7)]
        raw = [i for i, r in enumerate(labels) if set(r)-{3, 4, 5}]
        hit = {i for i in raw if labels[i].items() <= z.items() and
               any(not labels[i].items() <= a.items() for a in tab.states[owner[i]])}
        assert (len(raw), len(hit)) == (837, 136)
        assert Fraction(sum(i >= 52 for i in hit), sum(i >= 52 for i in raw)) == Fraction(1, 7)
        # In the cubic table precondition on one complete vertex record.
        # With one or two tested indices this still gives odd extension counts.
        for i in hit:
            j = owner[i]
            r = next(r for r, a in enumerate(tab.states[j]) if not labels[i].items() <= a.items())
            mask = 1 << (j*9+r)
            assert not (mask & tab.masks[i])
            assert tab.fiber(mask, tab.masks[i]) == (0, 0)
            assert tab.fiber(mask, mask)[0] == 1
        for i in raw:
            if labels[i].get(p.mode) == 0 and labels[i].items() <= z.items():
                assert i in hit and tab.masks[i] == 0
                forced, remaining = reduce_rows(p.rows, {**pins(p.rows), **labels[i]})
                assert not remaining and forced == z
        print("K4 signed answer, cubic table, active labels", tag, tab.stats(), len(hit))
        both.extend((tag, i, i in hit) for i in raw)
    Random(0).shuffle(both)
    heads = [next(q[1:] for q in both if q[0] == t) for t in (0, 1)]
    assert heads == [(679, True), (493, True)]
    print("both first hits in seed 0", heads)


def labels(cell, decoded):
    """Use the exact raw label order. Constant-only labels do not belong to a cell."""
    remap = cell.owner[:]
    scopes = list(zip(cell.rows, cell.local))
    b0 = len(remap)
    if decoded:
        remap.append(None)
        split = []
        for (x, y, z), part in scopes:
            j = len(remap)
            remap.append(part)
            split += [((b0, x, j), part), ((-j, y, z), part)]
        scopes = split
    val = cell.true.copy()
    if decoded:
        val[b0] = 0
        for row, part in scopes[::2]:
            _, x, j = row
            val[j] = int(val[abs(x)] != int(x > 0))
    for i, part in enumerate(remap[1:], 1):
        for bit in (0, 1):
            yield part, "site", bit == val[i], part is not None and i == cell.switch[part]
    for row, part in scopes:
        scope = sorted(map(abs, row))
        for bits in product((0, 1), repeat=3):
            if all(bit == int(-i in row) for bit, i in zip(bits, scope)):
                continue
            yield (part, "row", all(val[i] == bit for bit, i in zip(bits, scope)),
                   part is not None and cell.switch[part] in scope)


def count_orders(c):
    n = c.size
    e = n*(n-1)//2
    carriers = 1+e+n*(n-4)
    sites = 1+3*carriers
    for split in (False, True):
        local = [[a[1:] for a in labels(c, split) if a[0] == i] for i in range(c.k)]
        account = Counter()
        for i, entries in enumerate(local):
            incident = sum(1 for row, part in zip(c.rows, c.local)
                           if part == i and any(v > c.switch[-1]+3*carriers for v in map(abs, row)))
            m = 4*carriers+e+6+18*n*(n-3)+incident
            assert len(entries) == 2*sites+(16 if split else 7)*m
            true = sum(flag for _, flag, _ in entries)
            true_rows = sum(flag and t == "row" for t, flag, _ in entries)
            compulsory = sum(flag and b for _, flag, b in entries)
            assert true == sites+(3 if split else 1)*m
            assert true_rows == (2 if split else 1)*m
            assert compulsory == 1+e+6+incident
            account[len(entries), true, true_rows, compulsory] += 1
        print("complete raw label census", n, "split", split, sorted(account.items()))
    # Price the preconditioned extension down through the last new vertex.
    for fixed in (0, 1):
        counts = [3**(n-2-j) for j in range(fixed, fixed+20)]
        assert all(int(x) == x and int(x) & 1 for x in counts) == (n >= 21+fixed)


def direct_closure(rows):
    """Cheaper positive comparator on this particular signing."""
    fixed, rest = reduce_rows(rows, pins(rows))
    choices = 0
    while rest:
        freq = Counter(abs(l) for row in rest for l in row)
        i = max(freq, key=freq.get)
        branches = [reduce_rows(rest, {**fixed, i: bit}) for bit in (0, 1)]
        choices += 2
        fixed, rest = max((pair for pair in branches if pair), key=lambda pair: len(pair[0]))
    return fixed, choices


def local_audit():
    rnd = Random(5251)
    seen = 0
    for p, n in product((2, 3), range(3, 8)):
        for _ in range(32):
            rows = tuple(tuple(v*rnd.choice((-1, 1)) for v in rnd.sample(range(1, n+1), 3))
                         for _ in range(rnd.randrange(1, 6*n)))
            f = affine_step(rows, p)
            w = read(rows, prime=p)
            for bits in product((0, 1), repeat=n):
                if all(any(bits[abs(l)-1] == (l > 0) for l in row) for row in rows):
                    assert f is not None and all(bits[v-1] == x for v, x in f[0].items())
                    seen += 1
            if w is not None:
                assert all(any(w[abs(l)] == (l > 0) for l in row) for row in rows)
    assert seen == 3131
    print("brute checks on 320 inputs, retained witnesses", seen)


def addresses():
    # Small palette, literal guard check against expansion on all field points.
    from rechecking_the_cubic_encoder_after_a_tentative_sat_pin import Pigeons
    for q in (2, 3, 4, 12):
        f = Field(16)
        p = Program(1)
        s = Selector(read(p.rows), p.rows, 1, q=q)
        old = Pigeons(1, q=q, copies=0)
        # Old chart has one extra marked input, one private row and optional copy.
        assert s.prefix_sites+1 == old.n
        assert len(old.rows)-s.prefix_rows in (1, 2)
        literal = (b"\1\0"*s.prefix_sites + s.variables +
                   (b"\1"+bytes(6))*s.prefix_rows + s.records)
        assert sum(literal) == s.sites+s.rows
        for x in range(16):
            assert s.evaluate(f, x) == f.eval(literal, x)
    print("literal selector polynomials", 64)

    reports = []
    for n in (21, 22):
        host = Charge(n, 2, [(0, 1)])
        count_orders(host)
        rows, expected = host.scramble(90+n)
        assert chart(rows) is None
        assert len(affine_step(rows, 2)[0]) == 3
        assert read(rows) == expected
        cheap, choices = direct_closure(rows)
        assert cheap == expected and choices == 4
        no = Charge(n, 2, [(0, 1)], negative=True).scramble(90+n)[0]
        assert len(affine_step(no, 2)[0]) == 4
        assert affine_step(no, 3) is None and proposal(no, 0) is None
        print("source sites, clauses, comparator trials", len(expected), len(rows), choices)
        if n == 22:
            continue
        for sign in (0, 1):
            selector = proposal(rows, sign)
            assert selector.labels == 1953975779
            assert (selector.d, selector.m, selector.Q) == (20, 649, 1 << 38)
            assert selector.B == 1 << 3040
            if sign == 0:
                f = Field(selector.Q)
                assert f.modulus == 274877907043
            start = [0, 1]*19+[2]
            v = [0]*39
            v[1] = 1
            a = selector.evaluate(f, 2)
            b = selector.dense(f, start, v, 7)
            assert a and b
            # Exactly the even samples keep the first binary form active.
            assert b == f.eval([a if i % 2 == 0 else 0 for i in range(649)], 7)
            h = b & -b
            h = min(h, f.rotation(h), f.rotation(f.rotation(h)))
            triple, lead, stitch = selector.address_rows(f, start, v, 7, h)
            assert sum(triple) == 2 and any(lead) and lead == stitch
            reports.append((a, b))
            print("public label count, sign, evaluations, address", selector.labels,
                  sign, (a, b), triple, lead, stitch)
    assert reports == [(124396455333, 65113440843), (183718480928, 150195323632)]


def shorter():
    """Price every emitted row of the shortened two-axis layout on both signs."""
    import numpy as np
    from check_a_majority_of_misleading_prism_syndrome_layers import rows_of, syndrome
    from check_public_pairs_after_omitting_one_binary_form import build, decoder, mask
    from verifying_a_public_pair_without_a_supplied_lift import split, verify_pair, xor
    dec = decoder()
    for sign in (0, 1):
        model, w, _ = build(dec, sign, False)
        rows = rows_of(model)
        clean = split(model, {i for i, bit in enumerate(w) if bit})
        expect = syndrome(rows, np.frombuffer(clean, dtype=np.uint8))
        x = bytearray(model.size)
        # Endpoint ties in the prefix. Interior checks are ordered by chain.
        t0 = model.finish - (3*model.k-2)*len(model.triples)
        for i in np.flatnonzero((rows[:t0, 1] >= model.fixed) &
                                (rows[:t0, 1] < model.finish)):
            group, slot = divmod(int(rows[i, 1])-model.fixed, 3*model.k)
            if slot < 2:
                x[i] = w[model.triples[group][slot]]
        for j, group in enumerate(model.triples):
            x0, x1, x2 = map(w.__getitem__, group)
            assert x0 ^ x1 == x2
            i = t0 + (3*model.k-2)*j + 3*(model.k//2-1)
            x[i+1] = x1 ^ x2
            x[i+2] = x0 ^ x2
        assert x == expect
        shift = bytearray(model.size)
        for i in model.ones:
            shift[i] = 1
        ok, left, right = verify_pair(model, dec, shift, x)
        other = xor(clean, model.lift(mask(w)))
        assert ok and left[0] ^ right[0] == sign
        assert (sum(clean), sum(other)) == (270336, 306240+2*sign)
        print("shortened explicit address rows, weight, signs", len(x), sum(x),
              sum(clean), sum(other), left, right)


if __name__ == "__main__":
    first_hits()
    local_audit()
    addresses()
    shorter()
