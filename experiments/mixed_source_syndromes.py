"""Mixed 2SAT/parity, root separation, and reserve-lifting controls."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from random import Random

from rank_one_intertwiner_groups import basis, combine, kernel, reduce_word


def bits(word):
    while word:
        b = word & -word
        yield b.bit_length()-1
        word ^= b


def union(words):
    ans = 0
    for w in words:
        ans |= w
    return ans


def fits(x, exclusions):
    return not any(x & edge == edge for edge in exclusions)


def representative(columns, target):
    pivots = {}
    for i, value in enumerate(columns):
        coeff = 1 << i
        while value:
            pos = value.bit_length()-1
            if pos not in pivots:
                pivots[pos] = value, coeff
                break
            b, c = pivots[pos]
            value ^= b
            coeff ^= c
    answer = 0
    while target:
        p = target.bit_length()-1
        if p not in pivots:
            return None
        b, c = pivots[p]
        target ^= b
        answer ^= c
    return answer


def orient(adj):
    remaining = set(range(len(adj)))
    out = [set() for _ in adj]
    while remaining:
        v = min(remaining, key=lambda j: (len(adj[j] & remaining), j))
        remaining.remove(v)
        out[v] = adj[v] & remaining
    return out


class ClosedSystem:
    def __init__(self, columns, implications, exclusions):
        self.columns = columns
        self.n = len(columns)
        self.exclusions = [1 << i | 1 << j for i, j in exclusions]
        self.closures = [1 << i for i in range(self.n)]
        for i, j in implications:
            self.closures[i] |= 1 << j
        for k in range(self.n):
            for i in range(self.n):
                if self.closures[i] >> k & 1:
                    self.closures[i] |= self.closures[k]
        # Fixtures are already in the quotient of equivalent sites and
        # impossible single positive pins, with the baseline gauged to zero.
        assert all(fits(c, self.exclusions) for c in self.closures)
        assert len(set(self.closures)) == self.n

    def valid(self, x):
        return fits(x, self.exclusions) and all(self.closures[i] & ~x == 0 for i in bits(x))

    def roots(self, x):
        reached = union(self.closures[i] ^ (1 << i) for i in bits(x))
        return x & ~reached

    def prune(self, word, columns):
        original = combine(columns, word)
        while True:
            indices = list(bits(self.roots(word)))
            dep = kernel([columns[i] for i in indices])
            if not dep:
                assert self.valid(word) and combine(columns, word) == original
                return word
            word ^= sum(1 << indices[k] for k in bits(dep[0]))


class RootSearch:
    def __init__(self, system, columns):
        self.system = system
        self.cols = columns
        self.candidates = [i for i, a in enumerate(columns) if a]
        count = len(self.candidates)
        self.overlap = [set() for _ in range(count)]
        conflict = [set() for _ in range(count)]
        nonzero = sum(1 << i for i in self.candidates)
        for j, k in combinations(range(count), 2):
            a = system.closures[self.candidates[j]]
            b = system.closures[self.candidates[k]]
            if a & b & nonzero:
                self.overlap[j].add(k)
                self.overlap[k].add(j)
            if not fits(a | b, system.exclusions):
                conflict[j].add(k)
                conflict[k].add(j)
        self.out = orient(conflict)

    def try_mask(self, mask, target):
        red = set(bits(mask))
        kept = {v for v in red if self.out[v].isdisjoint(red)}
        words = []
        while kept:
            root = kept.pop()
            group = {root}
            queue = [root]
            while queue:
                v = queue.pop()
                new = self.overlap[v] & kept
                kept -= new
                group.update(new)
                queue.extend(new)
            words.append(union(self.system.closures[self.candidates[i]] for i in group))
        coeff = representative([combine(self.cols, w) for w in words], target)
        if coeff is None:
            return None
        result = union(words[i] for i in bits(coeff))
        assert self.system.valid(result) and combine(self.cols, result) == target
        return result


def brute_mixed():
    rng = Random(2026)
    full_checks = 0
    for _ in range(40):
        n = 6
        columns = [rng.randrange(8) for _ in range(n)]
        implications = [(u, v) for u, v in combinations(range(n), 2) if rng.randrange(6) == 0]
        # Keep individual closures possible after adding exclusions.
        dag = ClosedSystem(columns, implications, [])
        exclusions = [(u, v) for u, v in combinations(range(n), 2)
                      if not any(c >> u & c >> v & 1 for c in dag.closures) and rng.randrange(3) == 0]
        system = ClosedSystem(columns, implications, exclusions)
        reachable = {}
        for w in range(1 << n):
            if system.valid(w):
                reachable[combine(columns, w)] = w
                minimal = system.prune(w, columns)
                assert system.roots(minimal).bit_count() <= len(basis(columns))
        search = RootSearch(system, columns)
        for t in range(8):
            found = any(search.try_mask(s, t) is not None for s in range(1 << len(search.candidates)))
            assert found == (t in reachable)
            full_checks += 1
    # The common successor must be counted once, not twice. A separate
    # zero-column shared cone does not enter the overlap graph at all.
    for last in (0, 4):
        system = ClosedSystem([1, 2, last], [(0, 2), (1, 2)], [])
        search = RootSearch(system, system.columns)
        assert bool(search.overlap[0]) == bool(last)
        assert search.try_mask(3, 3 ^ last) == 7
    return full_checks


def field_control():
    # GF(32), using X^5+X^2+1, and five candidate roots. q>5*2^2.
    def mul(x, y):
        value = 0
        while y:
            if y & 1:
                value ^= x
            x <<= 1
            if x & 32:
                x ^= 0b100101
            y >>= 1
        return value

    def trace(x):
        t = 0
        for _ in range(5):
            t ^= x
            x = mul(x, x)
        assert t in (0, 1)
        return t

    masks = []
    for a, b in product(range(32), repeat=2):
        v = b
        row = 0
        for j in range(5):
            row |= trace(v) << j
            v = mul(v, a)
        masks.append(row)
    tested = 0
    for subset in combinations(range(5), 2):
        for vals in range(4):
            assert any(all(row >> i & 1 == vals >> j & 1 for j, i in enumerate(subset)) for row in masks)
            tested += 1
    for char in range(1, 32):
        assert abs(sum((-1)**((row & char).bit_count()) for row in masks)) <= len(masks)*4//32
    return tested


def reserve_graph(side):
    outer = side**2
    r = outer//4
    reserve_cols = [1 << (i//4) for i in range(outer)]
    outside_cols = [v ^ (1 << (r + i%4%3)) for i, v in enumerate(reserve_cols)]
    cols = reserve_cols + outside_cols
    edges = [(i, outer+i) for i in range(outer)]
    for i in range(outer):
        x, y = i % side, i//side
        edges += [(outer+i, outer+(x+1)%side+side*y),
                  (outer+i, outer+x+side*((y+1)%side))]
    system = ClosedSystem(cols, [], edges)
    frequency = Counter(cols)
    reserve = [i for i, c in enumerate(cols) if frequency[c] >= 3]
    assert reserve == list(range(outer))
    labels = [combine(cols, system.closures[i]) for i in reserve]
    vspace = basis(labels)
    quo = [reduce_word(a, vspace) for a in cols]
    h = len(basis(quo))
    blocks = [reserve[j::4] for j in range(4)]
    assert len(vspace) == r and h == 3 and all(len(basis([cols[i] for i in b])) == r for b in blocks)
    search = RootSearch(system, quo)
    # These are honest mask branches of the search, and are enough on this
    # family. No random pool or enumeration of general-field seeds is needed.
    masks = [sum(((i % side + i//side) % 2 == parity) << i for i in range(outer)) for parity in (0, 1)]
    for i in search.candidates:
        assert sum(any(not fits((1 << i) | (1 << j), system.exclusions) for j in b)
                   for b in blocks) <= 1
    rng = Random(31)
    for pattern in range(8):
        inner = (1 << r)-1 if pattern % 2 else rng.randrange(1 << r)
        target = inner | pattern << r
        y = next(w for mask in masks if (w := search.try_mask(mask, pattern << r)) is not None)
        y = system.prune(y, quo)
        assert system.roots(y).bit_count() <= h
        survivors = [i for i in reserve if fits(y | (1 << i), system.exclusions)]
        remaining = target ^ combine(cols, y)
        solve = representative([cols[i] for i in survivors], remaining)
        assert solve is not None
        final = y | sum(1 << survivors[j] for j in bits(solve))
        assert system.valid(final) and combine(cols, final) == target
        if inner == (1 << r)-1:
            assert final.bit_count() >= r
    return len(cols), len(basis(cols)), h


def general_reserve():
    # The two reserve closures have the same syndrome (2) and share only
    # zero-labeled site 4. Each outside root with label 1 blocks one reserve.
    cols = [2, 0, 2, 0, 0, 1, 1]
    implications = [(0, 1), (0, 4), (2, 3), (2, 4)]
    exclusions = [(0, 5), (2, 6)]
    system = ClosedSystem(cols, implications, exclusions)
    reserve = [0, 2]
    vs = basis([combine(cols, system.closures[i]) for i in reserve])
    quotient = [reduce_word(a, vs) for a in cols]
    assert len(basis(quotient)) == 1
    sc = RootSearch(system, quotient)
    for i in sc.candidates:
        surviving = [j for j in reserve if fits(system.closures[i] | system.closures[j], system.exclusions)]
        assert len(surviving) == 1
    reachable = {combine(cols, s) for s in range(1 << len(cols)) if system.valid(s)}
    for b in range(4):
        t = reduce_word(b, vs)
        y = next(v for m in range(4) if (v := sc.try_mask(m, t)) is not None)
        y = system.prune(y, quotient)
        rs = [system.closures[i] for i in reserve if fits(y | system.closures[i], system.exclusions)]
        c = representative([combine(cols, w) for w in rs], b ^ combine(cols, y))
        out = y | union(rs[j] for j in bits(c))
        assert system.valid(out) and combine(cols, out) == b and b in reachable


def token_costs(clauses):
    lits = [p for row in clauses for p in row]
    edges = [(1 << i) | (1 << j) for i, j in combinations(range(len(lits)), 2)
             if i//3 == j//3 or lits[i] == -lits[j]]
    total = 1 << len(lits)
    clauses_count = len(clauses)
    min_raw = min_indep = clauses_count
    for s in range(total):
        bad = sum((s & edge) == edge for edge in edges)
        parity_bad = sum(1-(s >> (3*i) & 7).bit_count() % 2 for i in range(clauses_count))
        min_raw = min(min_raw, bad+parity_bad)
        if not bad:
            covered = sum(bool(s >> (3*i) & 7) for i in range(clauses_count))
            assert clauses_count-covered == parity_bad
            min_indep = min(min_indep, parity_bad)
    n = max(map(abs, lits))
    old = min(sum(not any(bool(x >> (abs(l)-1) & 1) == (l > 0) for l in row) for row in clauses)
              for x in range(1 << n))
    assert old == min_raw == min_indep
    return total


def token_control():
    nwords = token_costs([(1, 2, 3), (-1, 2, -3), (1, -2, 3), (-1, -2, -3)])
    # A genuine NO of eight clauses on one triple. Enumerate independent
    # selections by consistent old assignments, not all 2^24 token words.
    rows = [tuple(-i if f >> (i-1) & 1 else i for i in (1, 2, 3)) for f in range(8)]
    for source in (rows, rows[1:]):
        best = 8
        for x in range(8):
            correct = [[i for i, l in enumerate(row) if bool(x >> (abs(l)-1) & 1) == (l > 0)]
                       for row in source]
            best = min(best, sum(not first for first in correct))
        assert best == int(len(source) == 8)
    # At x=0 precisely the forbidden-000 clause fails. Retain this clause and
    # remove another to obtain a YES with the same one-hole public reserve.
    for source in (rows, rows[:-1]):
        R = [next((3*j+i for i,l in enumerate(row) if l < 0), None) for j,row in enumerate(source)]
        present = [i for i in R if i is not None]
        assert len(source)-len(present) == 1
        assert len({i//3 for i in present}) == len(present)
        assert all(source[i//3][i%3] < 0 for i in present)
    return nwords


def partial_reserve(clauses):
    """Choose an independent color and fix its neighbors by conditional means."""
    def loss(rows, word):
        return sum(all(bool(word >> (abs(l)-1) & 1) != (l > 0) for l in row) for row in rows)

    def masks(sites):
        for values in product((0, 1), repeat=len(sites)):
            yield sum(v << i for v, i in zip(values, sites))

    variables = sorted({abs(l)-1 for row in clauses for l in row})
    scopes = [{abs(l)-1 for l in row} for row in clauses]
    adj = {i: set().union(*(s-{i} for s in scopes if i in s)) for i in variables}
    incident = {i: [row for row, scope in zip(clauses, scopes) if i in scope] for i in variables}
    colors, tables, active = {}, {}, set()
    for i in variables:
        used = {colors[j] for j in adj[i] if j in colors}
        colors[i] = next(c for c in range(len(used)+1) if c not in used)
        table = {}
        for x in masks(sorted(adj[i])):
            off, on = loss(incident[i], x), loss(incident[i], x | (1 << i))
            table[x] = (min(off, on), int(on < off))
            if on != off:
                active.add(i)
        tables[i] = table
    delta = max(map(len, incident.values()))
    best_color = max(set(colors.values()), key=lambda c: sum(colors[i] == c for i in active))
    selected = {i for i in active if colors[i] == best_color}
    factors = [{x: val for x, (val, bit) in tables[i].items()} for i in sorted(selected)]
    for row, scope in zip(clauses, scopes):
        if not (scope & selected):
            factors.append({x: loss([row], x) for x in masks(sorted(scope))})
    factor_scopes = [union(table.keys()) for table in factors]

    def mean(fixed, value):
        total = Fraction()
        for scope, table in zip(factor_scopes, factors):
            keep = scope & fixed
            total += Fraction(sum(v for x, v in table.items() if (x ^ value) & keep == 0),
                              1 << (scope & ~keep).bit_count())
        return total

    fixed = word = 0
    start = mean(fixed, word)
    for i in variables:
        if i not in selected:
            fixed |= 1 << i
            if mean(fixed, word | (1 << i)) < mean(fixed, word):
                word |= 1 << i
    for i in selected:
        context = word & union(1 << j for j in adj[i])
        word |= tables[i][context][1] << i
    obtained = loss(clauses, word)
    assert obtained <= start <= Fraction(len(clauses)-len(selected), 8)
    return obtained, len(active), delta


def fourier_reserve(clauses):
    coeffs = Counter()
    for row in clauses:
        for k in (1, 2, 3):
            for subset in combinations(row, k):
                mask = sum(1 << (abs(l)-1) for l in subset)
                coeffs[mask] += (-1)**sum(l < 0 for l in subset)
    rows = [s for s, c in coeffs.items() if c]
    active = union(rows)
    pivots = []
    for s in rows:
        if representative(pivots, s) is None:
            pivots.append(s)
    u = 0
    for k, s in enumerate(pivots):
        determined = ~union(pivots[k+1:])
        if ((u ^ s) & determined).bit_count() > (u & determined).bit_count():
            u ^= s
    assert 2*u.bit_count() >= active.bit_count()
    chosen = [pivots[j] for j in bits(representative(pivots, u))]
    while True:
        for s in rows:
            if s in chosen:
                continue
            comb = representative(chosen, s)
            if comb is not None:
                assert comb.bit_count() >= 2
                chosen = [row for j, row in enumerate(chosen) if not (comb >> j & 1)] + [s]
                break
        else:
            break
    assert combine(chosen, (1 << len(chosen))-1) == u
    assert 6*len(chosen) >= active.bit_count()
    signs = sum(int(coeffs[s] > 0) << j for j, s in enumerate(chosen))

    def eight_mean(fixed, parities):
        value = len(clauses)
        for s in rows:
            comb = representative(fixed, s)
            if comb is not None:
                value += coeffs[s] * (-1)**((comb & parities).bit_count())
        return value

    fixed = list(chosen)
    initial = eight_mean(fixed, signs)
    assert initial == len(clauses) - sum(abs(coeffs[s]) for s in chosen)
    n = max(abs(l) for row in clauses for l in row)
    for i in range(n):
        if representative(fixed, 1 << i) is None:
            pin = 1 << len(fixed)
            fixed.append(1 << i)
            if eight_mean(fixed, signs | pin) < eight_mean(fixed, signs):
                signs |= pin
    x = sum(((representative(fixed, 1 << i) & signs).bit_count() % 2) << i for i in range(n))
    loss = sum(all(bool(x >> (abs(l)-1) & 1) != (l > 0) for l in row) for row in clauses)
    assert 8*loss == eight_mean(fixed, signs) <= initial
    return loss, active.bit_count()


def partial_reserve_control():
    rng = Random(493)
    for sample in range(12):
        witness = rng.randrange(256)
        clauses = []
        while len(clauses) < 40:
            row = tuple(j * rng.choice((-1, 1)) for j in rng.sample(range(1, 9), 3))
            if any(bool(witness >> (abs(l)-1) & 1) == (l > 0) for l in row):
                clauses.append(row)
        loss, active, delta = partial_reserve(clauses)
        assert delta * active >= len(clauses)
        assert loss <= len(clauses) * (Fraction(1, 8)-Fraction(1, 8*delta*(2*delta+1)))
        f_loss, f_active = fourier_reserve(clauses)
        assert active == f_active and 48*f_loss <= 6*len(clauses)-active
    flat = [tuple(sign*j for j, sign in zip((1, 2, 3), signs))
            for signs in product((-1, 1), repeat=3)]
    assert partial_reserve(flat) == (1, 0, 8)
    assert fourier_reserve(flat) == (1, 0)


if __name__ == '__main__':
    tests = brute_mixed()
    patterns = field_control()
    general_reserve()
    nwords = token_control()
    partial_reserve_control()
    print(f"{tests} arbitrary mixed targets vs full enumeration; overlapping nonzero and zero cones checked.")
    print(f"GF(32) mask family covers all {patterns} prescribed two-site patterns; true and quotient lifts passed.")
    for side in (4, 8):
        n, before, after = reserve_graph(side)
        print(f"{side}x{side} torus: {n} constrained sites, full rank {before}, certified quotient rank {after}.")
    print(f"{nwords} raw token words plus eight-clause NO and exact-search one-hole YES/NO controls.")
    print("Color-conditional and Walsh partial reserves passed on 12 planted 40-row sources and a flat NO.")
