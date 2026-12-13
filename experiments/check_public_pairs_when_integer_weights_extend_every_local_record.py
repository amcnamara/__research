"""Two public formulas with the same signed pair counts, opposite feasibility."""
from collections import Counter
from itertools import combinations, product
from random import Random
from sys import argv

from all_characteristics_on_one_rigid_mask import integer_feasible
from compressed_public_address_on_a_verified_sat_assignment import Field
from integer_weights_after_pinning_a_public_prime_table import audit
from recovering_prime_labels_from_partial_public_tables import read, proposal


def scopes(side):
    def add(i, u, v):
        x, y = divmod(i, side)
        return side*((x+u) % side)+(y+v) % side

    for u, v in (((1, 0), (0, 1)), ((2, 1), (1, 3))):
        for i in range(side**2):
            yield i, add(i, *u), add(i, *v)


def pair(p, seed, exponent=1):
    """Keep alphabet and helper names, signs, scopes and extra tuples identical."""
    assert p >= 11 and exponent >= 1
    side = p**exponent
    n = side*side
    rng = Random(seed)
    names = rng.sample(range(1, n*(2*p-3)+4), n*(2*p-3)+3)

    def take():
        return names.pop()*rng.choice((-1, 1))

    pad = [take() for _ in range(3)]
    planted = {abs(x): int(x < 0) for x in pad}
    common = [tuple(-x if a >> j & 1 else x for j, x in enumerate(pad))
              for a in range(1, 8)]
    w = [rng.randrange(p) for _ in range(n)]
    cells = [tuple(take() for _ in range(p)) for _ in range(n)]
    for i, g in enumerate(cells):
        order = rng.sample(g, p)
        hit = order.index(g[w[i]])
        z = [take() for _ in range(p-3)]
        planted.update({abs(x): int((j == hit) == (x > 0)) for j, x in enumerate(order)})
        planted.update({abs(x): int((j+1 < hit) == (x > 0)) for j, x in enumerate(z)})
        common.extend((-x, -y, pad[0]) for x, y in combinations(g, 2))
        common.append((order[0], order[1], z[0]))
        common.extend((-a, order[j+2], z[j+1]) for j, a in enumerate(z[:-1]))
        common.append((-z[-1], order[-2], order[-1]))
    assert not names
    left, right = [], []
    for j, (x, y, z) in enumerate(scopes(side)):
        a, b, c = cells[x], cells[y], cells[z]
        h = (w[x]+w[y]-w[z]) % p
        changed = j in (n, n+side)
        u, v = rng.randrange(p), rng.randrange(p)
        extra = u, v, (u+v-h+(-1 if changed else 1)) % p
        for i, k, l in product(range(p), repeat=3):
            if (i, k, l) == extra:
                continue
            row = -a[i], -b[k], -c[l]
            if (i+k-l) % p == h:
                if changed:
                    right.append(row)
            elif changed and (i+k-l) % p == (h+2) % p:
                left.append(row)
            else:
                common.append(row)
    assert len(left) == len(right) == 2*p*p
    # Cancellation of common signed clauses proves equality on the full inputs.
    pairs = lambda rows: Counter(pair for r in rows for pair in combinations(sorted(r), 2))
    assert pairs(left) == pairs(right)
    assert Counter(x for r in left for x in r) == Counter(x for r in right for x in r)
    rng.shuffle(right)
    rng.shuffle(left)
    shared = [tuple(rng.sample(r, 3)) for r in common]
    yes = shared+[tuple(rng.sample(r, 3)) for r in left]
    no = shared+[tuple(rng.sample(r, 3)) for r in right]
    rng.shuffle(yes)
    rng.shuffle(no)
    return yes, no, planted


def integer_control(p):
    def column(x, y, z):
        return [int(d == k) for d in (x, y, z) for k in range(p)]

    records = [column(x, y, (x+y) % p) for x, y in product(range(p), repeat=2)]
    for i in range(p):
        assert integer_feasible(list(map(list, zip(*records))), column(0, 0, i)) == (i == 0)
        full = records+[column(0, 0, 1)]
        assert integer_feasible(list(map(list, zip(*full))), column(0, 0, i))
    print("old integer test, order and point targets on each table", p, p)


def run(p):
    yes, no, planted = pair(p, 5251)
    print("sites, rows, replacements", len(planted), len(yes), 2*p*p)
    field = None
    for i, rows in enumerate((yes, no)):
        assert read(rows) == (None if i else planted)
        result = audit(rows)
        assert (result[-1][1] > 0) == bool(i)
        print("recovered", "NO" if i else "YES", result)
        for sign in (0, 1):
            result = proposal(rows, sign)
            if i:
                assert result is None
                continue
            if field is None:
                field = Field(result.Q)
            assert result.Q == 1 << 38
            point = [0, 1]*19+[2]
            direction = [0]*39
            direction[1] = 1
            hit = result.dense(field, point, direction, 7)
            assert hit
            h = hit & -hit
            h = min(h, field.rotation(h), field.rotation(field.rotation(h)))
            triple, tie, stitch = result.address_rows(field, point, direction, 7, h)
            assert sum(triple) == 2 and any(tie) and tie == stitch
            print("signed labels, mark, field symbol, row answers",
                  result.labels, sign, hit, triple, tie, stitch)


if __name__ == "__main__":
    for q in (5, 7, 11):
        integer_control(q)
    run(11)
    if "--shorter" in argv:
        from check_interleaved_public_pivots_and_the_ternary_charge import shorter
        shorter()
