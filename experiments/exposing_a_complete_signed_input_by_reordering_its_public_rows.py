"""One reader can be expensive to reproduce and useless for public choice.

These are exact deterministic tests. No sampling from a conditional law.
The evidence uses the original signed active entries and their two trial
prefixes. The common body is stored once for all permutations of its pins.
"""
from collections import Counter
from itertools import permutations, product
from math import factorial
from types import SimpleNamespace

from one_activation_body_for_all_hashes_and_parity_masks import bits
from permuting_the_same_raw_pairs_at_the_missing_public_label import (
    literal_rows, HashBody, read_source, public_rows, outputs, matches,
)
from shortening_the_fresh_cubic_parity_challenge_after_the_herald import (
    modulus, multiply, packed,
)


def pack_source(rows, n):
    return sum((bits(abs(v), n.bit_length()) + (int(v < 0),)
                for row in sorted(rows) for v in row), ())


def integer(chunk):
    return sum(v << i for i, v in enumerate(chunk))


def split(h, n):
    w = (n+1).bit_length()
    u = integer(h[:w]) if integer(h[w:2*w]) >= 4 else 0
    end = 2*w+u*(n+1)
    return (h[:2*w], tuple(h[t:t+n+1] for t in range(2*w, end, n+1)), h[end:])


def read(prefix, rows, suffix, signed):
    keys = tuple(integer(r[1:]) for r in rows)
    assert len(set(keys)) == len(rows)
    rank = 0
    for i, x in enumerate(keys):
        rank = rank*(len(rows)-i) + sum(y < x for y in keys[i+1:])
    ordered = sorted(zip(keys, rows))
    core = prefix + sum((row for _, row in ordered), ()) + suffix + signed
    return rank, core[rank] if rank < len(core) else 0


def signed_orders(secret):
    cnf, A, B, records = literal_rows(secret)
    p = HashBody(31, cnf)
    shape = SimpleNamespace(n=p.n, old=p.old, mark=p.mark)
    assert len(cnf) == 101 and p.prefix == 2798
    cores = {}
    for moved, sign in product(range(2), repeat=2):
        eq = tuple((row << 1) | int(moved and j == 0)
                   for j, row in enumerate(B if moved else A))
        history = p.history(7, 4, [*eq]+[0]*(p.q-8), 1 << 15, sign)
        trial = public_rows(p, None, history)
        assert trial[0][p.mark:] == trial[1][p.mark:]
        assert all(trial[b][:p.mark] == tuple((i,1+a,1+a) for i,a in
                                              enumerate((*history, b))) for b in (0, 1))
        got = read_source(shape, trial[0])
        assert got == set(cnf)
        signed = pack_source(got, p.names)
        pins = tuple(y-1 for _, y, _ in trial[1][:p.prefix])
        head, body, tail = split(pins, p.names)
        expected = p.history(7, 4, sorted(eq)+[0]*(p.q-8), 1 << 15, sign) + signed
        assert len(expected) == 4616
        seen = [None]*factorial(7)
        x = records[127+4*moved+3*secret]
        hit = {y for y in records.values() if matches(eq, y)}
        assert hit == {x}
        for order in permutations(body):
            # All permutations use the same suffix and the same bits of x.
            assert matches(tuple(integer(row) for row in order), x)
            rank, out = read(head, order, tail, signed)
            assert seen[rank] is None
            seen[rank] = out
        assert tuple(seen) == expected+(0,)*(len(seen)-len(expected))
        cores[moved, sign] = expected
        del trial
    print("registered secret", secret, len(cores)*factorial(7), "orders, recovered bits",
          len(cores)*len(expected))
    ordinary = {}
    for y in range(1, 128):
        solutions = [x for x in records.values() if outputs(A, x) == y]
        b, = {(x >> 14) & 1 for x in solutions}
        eq = [(a << 1) | (y >> i & 1) for i, a in enumerate(A)]
        # The original matching is already sorted by numerical mask.
        assert eq == sorted(eq)
        h = p.history(7, 4, eq+[0]*(p.q-8), 1 << 15, 0)
        ordinary[y] = b, h+signed
    return cores, ordinary


def balanced_vectors(g):
    """Count all possible output patterns at 2g different public inputs."""
    mask = (1 << g)-1
    ans = []
    gap = g*g
    for bits_out in range(1 << (2*g)):
        zeros = (bits_out & mask).bit_count()
        ones = (bits_out >> g).bit_count()
        last = bits_out >> (2*g-1)
        positives = g*zeros+(g+1)*ones-g*last
        minority = min(positives, 2*g*g-positives)
        assert minority >= 0
        if minority == g*g:
            ans.append(bits_out)
        else:
            gap = min(gap, g*g-minority)
    assert ans == [mask, mask << g] and gap == 1
    return ans


def weighted(ordinary):
    g = 8
    for sign in (0,1):
        # A public orientation change is included in every answer.
        ys = sum(([y for y in ordinary if (ordinary[y][0] ^ sign) == v][:g]
                  for v in (0,1)), [])
        assert len(set(ys)) == 2*g
        truth = sum((ordinary[y][0]^sign) << j for j,y in enumerate(ys))
        # Toggle just a single answer per incorrect rule. The final rule
        # misses the lightest positive element and reaches equality in the gap.
        table = [truth ^ (1 << i) for i in range(g,2*g)]
        counts = [g]*g+[g+1]*(g-1)+[1]
        assert sum(counts) == 2*g*g
        def debt(f):
            return min(sum(c for i,c in enumerate(counts)
                           if (f >> i & 1) == b) for b in (0,1))
        assert debt(truth) == 64 and max(map(debt, table)) == 63
        for j,f in enumerate(table):
            assert f >> j & 1 == f >> (j+g) & 1
        assert truth in balanced_vectors(g)
        print("sign", sign, "old labels", ys, "costs", list(map(debt,table)), debt(truth))


def polynomial(y, length, k, z):
    v = 0
    for i in reversed(range(0, length, k)):
        v = multiply(v, z, k, modulus(k)) ^ ((y >> i) & ((1 << k)-1))
    return v


def threshold(xs, ys, t):
    n = len(xs)+len(ys)
    a, b = Counter(xs), Counter(ys)
    mass = a+b
    heavy = {z for z,w in mass.items() if t*w > n}
    one = {z for z in heavy if b[z] > a[z]}
    thresholds = [0]+[z+1 for z in sorted(mass) if z not in heavy]
    def out(z, h):
        return int(z in one if z in heavy else z < h)
    scores = [(abs(2*sum(out(z, h) for z in xs+ys)-n),h) for h in thresholds]
    err, h = min(scores)
    assert len(heavy) < t and err*t <= n
    return (n-err)//2, len(heavy), h


def compact(table):
    # Only seven bits vary over these 127 forced histories. Verify this
    # directly and grant the public dictionary for constants here.
    pivot = table[1][1]
    varying = [i for i,x in enumerate(pivot) if any(v[i] != x for _,v in table.values())]
    assert varying == [12+32*j for j in range(7)]
    pools = [[y for y in table if table[y][0] == j] for j in (0,1)]
    for y in table:
        assert y == integer([table[y][1][j] for j in varying])
    tests = [([1]*4, [3,17,19,3])]
    for e in range(1,11):
        n = 1 << e
        tests += [(x, y) for x in ([1]*n, (pools[0]*n)[:n])
                  for y in ([2]*n,(pools[1]*n)[:n])]
    k, t = 4, 4
    q = 1 << k
    degree = (7-1)//k
    assert q >= degree*t*t
    masks = packed(7, k)
    n_good = 0
    prices = []
    for step, (X,Y) in enumerate(tests):
        assert len(X) == len(Y) and all(table[x][0] == 0 for x in X)
        assert all(table[y][0] == 1 for y in Y)
        n = len(X)
        def cost(a):
            ones = sum((a & x).bit_count() & 1 for x in X+Y)
            return min(ones,2*n-ones)
        assert all(sum((((a & x).bit_count() ^ (a & y).bit_count()) & 1)
                       for a in masks) >= q*(q-degree)//2
                   for x,y in set(zip(X,Y)))
        assert sum(map(cost, masks)) >= n*q*(q-degree)//2
        if not step:
            assert max(map(cost, range(128))) == max(map(cost,masks)) == 3
        collisions = []
        quotients = {}
        for z in range(q):
            x = [polynomial(i, 7, k, z) for i in X]
            y = [polynomial(i, 7, k, z) for i in Y]
            a, b = Counter(x), Counter(y)
            cross = sum(v*b[key] for key,v in a.items())
            collisions.append(cross)
            if t*t*cross <= n*n:
                quotients[z] = threshold(x, y, t)
                n_good += 1
        assert sum(collisions) <= n*n*degree
        assert quotients
        if not step:
            assert max(w for w,_,_ in quotients.values()) == 4
        prices.append(min(w/n for w,_,_ in quotients.values()))
    print("compact signed RHS", len(tests), "tables", n_good, "admissible thresholds",
          "minimum relative to half", min(prices), "tiny parity/best threshold 3/4")


def compressed_menu(table):
    """Count the collision charge before and after truncating the field value.

    Each old label determines seven variable bits in the registered input.
    The two classes have equal total weight, with repeats allowed.
    """
    k, t, keep = 6, 4, 5
    q = 1 << k
    assert q >= 2*t*t*((7-1)//k) and 1 << keep >= 2*t*t
    mod = modulus(k)
    pools = [[y for y in table if table[y][0] == j] for j in (0,1)]
    tests = [([1]*64,pools[1]+pools[1][:16]),
             ([1]*33+pools[0][:31],[2]*47+pools[1][:17]),
             (pools[0][:64],pools[1]+pools[1][:16]),
             ([1]*4,[3,17,19,3])]
    # Recheck that these are actual disjoint positions before introducing
    # the smaller field. Check the entire selector space, including zero.
    accepted = mixed = passed = 0
    for X, Y in tests:
        assert all(table[x][0] == 0 for x in X) and all(table[y][0] == 1 for y in Y)
        n = len(X)
        assert n == len(Y)
        cost = 0
        for z in range(q):
            at = {w:polynomial(w,7,k,z) for w in set(X+Y)}
            for r in range(q):
                mapping = {w:multiply(r,p,k,mod) % (1 << keep) for w,p in at.items()}
                xs = list(map(mapping.get,X))
                ys = list(map(mapping.get,Y))
                a, b = Counter(xs), Counter(ys)
                collisions = sum(v*b[u] for u,v in a.items())
                passed += 1
                cost += collisions
                if t*t*collisions > n*n:
                    continue
                accepted += 1
                mixed += any(t*(a[u]+b[u]) > 2*n for u in a.keys() & b.keys())
                w, _, _ = threshold(xs,ys,t)
                assert (n-w)*t <= n
        assert t*t*cost <= q*q*n*n
    assert mixed
    print("compressed menu", passed, "point/multiplier tests", accepted,
          "admissible,", mixed, "with a mixed heavy class")


def main():
    a, ordinary = signed_orders(0)
    b, _ = signed_orders(1)
    for key in a:
        differing = [i for i in range(len(a[key])) if a[key][i] != b[key][i]]
        assert differing and min(differing) >= 2798
        print("moved, sign", key, "differing source selectors", len(differing),
              "first", min(differing))
    weighted(ordinary)
    compact(ordinary)
    compressed_menu(ordinary)


if __name__ == "__main__":
    main()
