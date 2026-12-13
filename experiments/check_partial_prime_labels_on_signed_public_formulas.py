"""Signed public reception on incomplete local tables at growing prime order."""
from collections import Counter
from itertools import combinations, product
from random import Random
from sys import argv

from check_interleaved_public_pivots_and_the_ternary_charge import direct_closure
from compressed_public_address_on_a_verified_sat_assignment import Field
from local_prime_equations_for_a_first_public_prism_pair import (
    read as earlier, pins, reduce_rows,
)
from recovering_prime_labels_from_partial_public_tables import (
    clean, digit, groups, partition, proposal, read, table_basis,
)


def make(p, seed, *, mode=0, no=False, repeat=False, wide=False):
    """Modes 1,2,3 omit 1,2,p-3 per table. Mode 4 attacks greedy choices."""
    assert p >= 7 and mode in (0, 1, 2, 3, 4) and (not wide or mode in (0, 4))
    rng = Random(seed)
    n = p*p
    val = [rng.randrange(p) for _ in range(n)]
    cells = [tuple(range(4+i*p, 4+(i+1)*p)) for i in range(n)]
    rows = [tuple(-i if a >> (i-1) & 1 else i for i in (1, 2, 3)) for a in range(1, 8)]
    word = {i: 0 for i in (1, 2, 3)}
    for i, letters in enumerate(cells):
        order = rng.sample(letters, p)
        chosen = letters[val[i]]
        word.update({x: int(x == chosen) for x in letters})
        rows.extend((-x, -y, 1) for x, y in combinations(letters, 2))
        z = [4+n*p+i*(p-3)+j for j in range(p-3)]
        rows.append((order[0], order[1], z[0]))
        rows.extend((-z[j], order[j+2], z[j+1]) for j in range(p-4))
        rows.append((-z[-1], order[-2], order[-1]))
        word.update({x: int(order.index(chosen) > j+1) for j, x in enumerate(z)})

    def add(i, step):
        a, b = divmod(i, p)
        return p*((a+step[0]) % p) + (b+step[1]) % p

    for layer, (u, v) in enumerate((((1, 0), (0, 1)), ((2, 1), (1, 3)))):
        for i in range(n):
            j, k = add(i, u), add(i, v)
            h = (val[i]+val[j]-val[k]+int(no and layer and i == 0)) % p
            a, b, c = cells[i], cells[j], cells[k]
            d = (val[j]-val[i]-rng.choice((0, 1, 3))) % p
            ds = {d, (d+1) % p, (d+3) % p}
            if wide:
                ds = {(d+t) % p for t in range(2*p//3+1)}
            holes = [(x, y, z) for x, y, z in product(range(p), repeat=3)
                     if (y-x) % p not in ds or (x+y-z) % p != h]
            omit = set()
            if not no or (layer and i):
                if mode == 4:
                    if layer:
                        omit.add((val[i], (val[j]+1) % p, val[k]))
                elif mode < 3:
                    omit.update(rng.sample(holes, mode))
                else:
                    x = rng.randrange(p)
                    ys = [y for y in range(p) if (y-x) % p not in ds]
                    omit.update((x, y, (x+t-h) % p) for y, t in zip(ys, ys[1:]+ys[:1]))
            table = [(-a[x], -b[y], -c[z]) for x, y, z in holes if (x, y, z) not in omit]
            rows.extend(table)
            if repeat:
                rows.append(rng.choice(table))
    names = list(word)
    rename = {x: rng.choice((-1, 1))*y for x, y in zip(names, rng.sample(names, len(names)))}
    expected = {abs(y): word[x] ^ int(y < 0) for x, y in rename.items()}
    signed = [tuple(rename[abs(l)]*(1 if l > 0 else -1) for l in rng.sample(r, 3))
              for r in rows]
    rng.shuffle(signed)
    assert all(len(set(map(abs, r))) == 3 for r in signed)
    return signed, expected


def local_audit():
    """All two-deletion patterns, two shapes of shifts, plus three deletions."""
    for p, ds in ((5, (0, 1, 3)), (7, (0, 1, 3)), (7, (0, 1, 2))):
        scope = [list(range(j*p, (j+1)*p)) for j in range(3)]
        base = [(i, p+(i+d) % p, 2*p+(2*i+d) % p) for d in ds for i in range(p)]
        holes = sorted(set(product(*scope))-set(base))
        for q in (2, 3, 5, 7, 11):
            assert 3*p-len(table_basis(q, base)) == 2+int(q == p)
        assert 3*p-len(table_basis(p, base[:2*p])) == p+1
        seen = Counter()
        for z in combinations(holes, 2):
            keep = tuple(clean(p, base+list(z)))
            if keep not in seen:
                assert set(keep) <= set(base)
                assert digit(p, scope, keep) is not None
            seen[keep] += 1
        extra = [(i, p+(i+1) % 3, 2*p+2*i) for i in range(3)]
        dropped = clean(p, base+extra)
        assert digit(p, scope, dropped) is None
        print("offsets, omitted pairs, distinct retained sets, largest true loss, 3-hole nullity",
              p, ds, sum(seen.values()), len(seen), len(base)-min(map(len, seen)),
              3*p-len(table_basis(p, dropped)))
        if p == 7 and ds == (0, 1, 3):
            # A second legal table by swapping two letters. Both are consistent
            # with the same complement after six erasures of forbidden tuples.
            swapped = {(1-x if x < 2 else x, y, z) for x, y, z in base}
            common = set(base) | swapped
            assert len(common) == len(base)+6
            assert digit(p, scope, swapped) and digit(p, scope, base)
            assert len(table_basis(p, common)) == 3*p-2
            for i, j in combinations(range(3), 2):
                neigh = [{r[j] for r in base if r[i] == a} for a in scope[i]]
                assert all(len(a & b) == 1 for a, b in combinations(neigh, 2))


def closure_price(rows, expected, p):
    """Follow the unique word through actual maximum-frequency choices."""
    fixed, rest = reduce_rows(rows, pins(rows))
    degree = max(Counter(abs(x) for r in rest for x in r).values())
    passes = 0
    while True:
        freq = Counter(abs(x) for r in rest for x in r)
        x = max(freq, key=freq.get)
        if freq[x] < degree:
            break
        trials = [reduce_rows(rest, {**fixed, x: b}) for b in (0, 1)]
        win, lose = trials[expected[x]], trials[1-expected[x]]
        assert len(win[0])-len(fixed) == 1
        assert len(lose[0])-len(fixed) == 2*p-3
        fixed, rest = win
        passes += 1
    assert passes*13 >= p*p
    return passes


def singleton_trials(rows):
    """Give the competitor the groups and exact surviving partial tables."""
    fixed, rest = reduce_rows(rows, pins(rows))
    p, cells, owner = groups(rest)
    _, exclusions = partition(rest, cells, owner)
    tables = {}
    pairs = set()
    for t, holes in exclusions.items():
        for pair in combinations(t, 2):
            assert pair not in pairs
            pairs.add(pair)
        tables[t] = [r for r in product(*(cells[i] for i in t)) if r not in holes]
    checks = 0
    for root, cell in enumerate(cells):
        for literal in cell:
            # An arc-consistent nonempty subdomain certifies survival.
            domains = list(map(set, cells))
            domains[root] = {literal}
            for t, records in tables.items():
                if root in t:
                    for j, x in enumerate(t):
                        domains[x] &= {r[j] for r in records if literal in r}
            assert all(domains)
            for t, records in tables.items():
                a, b, c = (domains[x] for x in t)
                allowed = [r for r in records if r[0] in a and r[1] in b and r[2] in c]
                assert all({r[j] for r in allowed} == domains[x] for j, x in enumerate(t))
                checks += 1
    return checks


def public():
    for mode in range(4):
        rows, expected = make(7, 1, mode=mode, repeat=bool(mode))
        assert read(rows) == expected
        assert earlier(rows, integral=True) is None
        try:
            direct_closure(rows)
        except ValueError as failure:
            assert "empty" in str(failure)
        else:
            raise AssertionError("earlier closure succeeded")
        print("p=7, damage mode, proper clauses, names, direct miss",
              mode, len(rows), len(expected))
    for wide in (False, True):
        rows, expected = make(7, 2, mode=4, wide=wide)
        assert len(set(tuple(sorted(r)) for r in rows)) == len(rows)
        assert read(rows) == expected
        assert earlier(rows, integral=True) is None
        print("distinct p=7 rows, wide, forced shorter closures",
              len(rows), wide, closure_price(rows, expected, 7))
        if wide:
            print("pinned letter versus table checks", singleton_trials(rows))
        bad = make(7, 2, mode=4, no=True, wide=wide)[0]
        assert read(bad) is None
        for sign in (0, 1):
            assert proposal(bad, sign) is None
            a = proposal(rows, sign)
            assert a and a.Q == 1 << 38
            if sign == 0:
                field = Field(a.Q)
            point = [0, 1]*19+[2]
            direction = [0]*39
            direction[1] = 1
            hit = a.dense(field, point, direction, 7)
            assert hit
            h = hit & -hit
            h = min(h, field.rotation(h), field.rotation(field.rotation(h)))
            triple, tie, stitch = a.address_rows(field, point, direction, 7, h)
            assert sum(triple) == 2 and any(tie) and tie == stitch
            print("true labels, wide, mark, field symbol, row pairs",
                  a.labels, wide, sign, hit, triple, tie, stitch)
    rows, expected = make(11, 1, mode=3, repeat=True)
    assert read(rows) == expected
    print("p=11, eight omissions and one repeat per table", len(rows), len(expected))


if __name__ == "__main__":
    local_audit()
    public()
    if "--shorter" in argv:
        from check_interleaved_public_pivots_and_the_ternary_charge import shorter
        shorter()
