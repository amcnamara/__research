"""Recovered words, propagation costs and signed address tests on two ternary grids."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from random import Random

from check_interleaved_public_pivots_and_the_ternary_charge import direct_closure
from compressed_public_address_on_a_verified_sat_assignment import Field, proposal
from local_prime_equations_for_a_first_public_prism_pair import (
    affine_step, one_hot_rows, pins, read, reduce_rows,
)


def formula(t, shift, seed, *, extra=True, no=False):
    """The generator's bit dictionary is used only after invoking the receiver."""
    assert t >= 9 and t % 3 == 0
    rng = Random(seed)
    n = t*t
    trits = list(range(n))
    x = [rng.randrange(3) for i in trits]
    y = [(v+shift) % 3 for v in x]
    left, right = [[tuple(5+3*(side*n+i)+r for r in range(3))
                    for i in trits] for side in (0, 1)]
    truth = {1: 0, 2: 0, 3: 0, 4: shift}
    rows = [tuple(-i if a >> (i-1) & 1 else i for i in (1, 2, 3)) for a in range(1, 8)]
    for u, v in zip(left+right, x+y):
        truth.update({name: int(r == v) for r, name in enumerate(u)})
        rows.append(u)
        rows.extend((-p, -q, 1) for p, q in combinations(u, 2))
    for u, v in zip(left, right):
        for r in range(3):
            rows.append((4, -u[r], v[r]))
            rows.append((-4, -u[r], v[(r+1) % 3]))

    def translate(i, u):
        a, b = divmod(i, t)
        return t*((a+u[0]) % t)+(b+u[1]) % t

    pairs = set()
    for layer, vals, u, v in ((left, x, (1, 0), (0, 1)), (right, y, (2, 1), (1, 3))):
        for i in trits:
            j, k = translate(i, u), translate(i, v)
            pairs.update(tuple(sorted(p)) for p in combinations((i, j, k), 2))
            h = (vals[i] + vals[j] - vals[k] + int(no and layer is right and i == 0)) % 3
            for a, b, c in product(range(3), repeat=3):
                if (a + b - c) % 3 != h:
                    rows.append((-layer[i][a], -layer[j][b], -layer[k][c]))
    assert len(pairs) == 6*n
    if extra:
        picked = [i for i in trits if i % 3 == 0 and (i//t) % 3 == 0]
        assert len(picked) == n//9 and pairs.isdisjoint(combinations(picked, 2))
        for a in range(0, len(picked), 3):
            rows.append(tuple(-left[i][(x[i]+rng.choice((1, 2))) % 3] for i in picked[a:a+3]))
    assert len(rows) == 50*n + 7 + extra*(n//27)
    assert len({tuple(sorted(row)) for row in rows}) == len(rows)

    renaming = list(truth)
    rng.shuffle(renaming)
    signed = {i: j*rng.choice((-1, 1)) for i, j in zip(truth, renaming)}
    word = {abs(signed[i]): truth[i] ^ int(signed[i] < 0) for i in truth}
    inst = [tuple(rng.sample([signed[abs(x)]*(1 if x > 0 else -1) for x in row], 3))
            for row in rows]
    rng.shuffle(inst)
    assert all(any(word[abs(v)] == (v > 0) for v in r) for r in inst) == (not no)
    return inst, word, abs(signed[4])


def merged(rows, pin):
    """Collapse all observed shifted copies at the supplied switch bit.

    Return the original three constants for the predecessor's public input.
    The incoming sign of every copy is allowed to change independently.
    """
    original = pins(rows)
    fixed, rest = reduce_rows(rows, {**original, **pin})
    assert fixed == {**original, **pin}
    owner = {x: frozenset(row) for row in one_hot_rows(rest) for x in row}
    binary = {frozenset(row) for row in rest if len(row) == 2}
    dest = {}
    for pair in binary:
        for a, b in (tuple(pair), tuple(reversed(tuple(pair)))):
            if -a in owner and b in owner:
                assert -a not in dest
                dest[-a] = b
    assert len(dest)*2 == len(owner)
    assert set(dest).isdisjoint(dest.values())
    for x in dest:
        assert {dest[y] for y in owner[x]} == owner[dest[x]]
    subst = {abs(y): x if y > 0 else -x for x, y in dest.items()}
    assert len(subst) == len(dest)

    out, seen = [], set()
    pad = min(original)
    pad = pad if original[pad] == 0 else -pad
    for row in rest:
        mapped = tuple((1 if i > 0 else -1)*subst.get(abs(i), abs(i)) for i in row)
        key = frozenset(mapped)
        if key & {-x for x in key} or key in seen:
            continue
        seen.add(key)
        out.append(mapped if len(mapped) == 3 else (*mapped, pad))
    out += [r for r in rows if all(abs(i) in original for i in r)]
    return out


def strict_miss(rows):
    try:
        direct_closure(rows)
    except ValueError as exc:
        if "max() iterable argument is empty" not in str(exc) and "max() arg is an empty" not in str(exc):
            raise
        return
    raise AssertionError("unexpected completion by the unchanged branch rule")


def scores(remaining, fixed, i):
    return [reduce_rows(remaining, {**fixed, i: bit}) for bit in (0, 1)]


def price_extra(rows, original, t, pin):
    """On a successful path with correct switch, count necessary short closures."""
    fixed, rest = reduce_rows(rows, {**pins(rows), **pin})
    owners = {abs(x): x for row in one_hot_rows(rest) for x in row}
    assert len(owners) == (6 if pin else 3)*t*t
    expected = 23 if pin else 40
    count = 0
    while True:
        freq = Counter(abs(l) for r in rest for l in r)
        name = max(freq, key=freq.get)
        if freq[name] != expected:
            break
        candidates = [i for i in freq if freq[i] == expected]
        assert len(candidates) == 3*(t*t//27-count)
        assert all((owners[i] > 0) != original[i] for i in candidates)
        p = original[name]
        options = scores(rest, fixed, name)
        assert options[p] and options[1-p]
        assert (len(options[p][0])-len(fixed), len(options[1-p][0])-len(fixed)) == (
            (1, 6) if pin else (1, 3))
        fixed, rest = options[p]
        count += 1
    assert count == t*t//27
    return count


def condition_success(rows, original, rng):
    """Price uniform row and literal order, conditional on a successful history."""
    fixed, rest = reduce_rows(rows, pins(rows))
    owner = {abs(x): x for row in one_hot_rows(rest) for x in row}
    steps = 0
    states = []
    while rest:
        freq = Counter(abs(l) for row in rest for l in row)
        assert max(freq.values()) <= 39
        eligible = {i for i, w in freq.items() if w == 39}
        if not eligible:
            break
        # Choose the first row containing an eligible indicator, then the
        # first such literal. Scale the exact multiplicity by 3! per row.
        live, total = [], 0
        for row in rest:
            options = [abs(l) for l in row if abs(l) in eligible]
            if not options:
                continue
            total += 6
            for i in options:
                if (owner[i] > 0) == original[i]:
                    live.extend([i]*(6//len(options)))
        assert 3*len(live) == total
        i = rng.choice(live)
        opts = scores(rest, fixed, i)
        picked = max(opts, key=lambda b: len(b[0]))
        assert picked[0][i] == original[i]
        assert sorted(len(b[0])-len(fixed) for b in opts) == [1, 3]
        fixed, rest = picked
        states.append((len(eligible), total))
        steps += 1
    assert steps*13 >= len(owner)//3
    return states


def check_scrambles():
    for seed in (0, 1):
        for shift in (0, 1):
            rows, goal, b = formula(9, shift, seed)
            assert pins(rows).keys() == goal.keys() - set(
                abs(x) for r in reduce_rows(rows, pins(rows))[1] for x in r)
            assert len(rows) == 4060 and len(goal) == 490
            assert len(affine_step(rows, 2, integral=True)[0]) == 3
            stage, rem = affine_step(rows, 3)
            assert stage == {**pins(rows), b: goal[b]} and len(rem) == 3810
            assert read(rows, integral=True) == goal
            c = Counter(abs(x) for r in reduce_rows(rows, pins(rows))[1] for x in r)
            assert c.most_common(1) == [(b, 486)]
            assert all(len(option[0]) == 4 for option in scores(rows, pins(rows), b))
            strict_miss(rows)
            n = price_extra(rows, goal, 9, {b: goal[b]})
            for assumed in (0, 1):
                compact = merged(rows, {b: assumed})
                assert len(compact) == 3250
                strict_miss(compact)
                val = read(compact, integral=True)
                if assumed != goal[b]:
                    assert val is None
                    continue
                assert val and val.items() <= goal.items()
                assert price_extra(compact, goal, 9, {}) == n
            negative = formula(9, shift, seed, no=True)[0]
            assert affine_step(negative, 3) is None
            print("shift, seed, signed switch, forced short steps on 490 and 246 names",
                  shift, seed, b, goal[b], n)


def check_uniform():
    for shift in (0, 1):
        rows, goal, b = formula(9, shift, 91+shift, extra=False)
        good = merged(rows, {b: goal[b]})
        assert len(good) == 3247 and read(rows, integral=True) == goal
        rng = Random(1+shift)
        states = [condition_success(good, goal, rng) for _ in range(8)]
        assert all(s[0] == (243, 6*3240) for s in states)
        # The bound concerns an actual single interleaved permutation.
        for _ in range(4):
            case = [tuple(rng.sample(r, 3)) for r in good]
            rng.shuffle(case)
            strict_miss(case)
        print("unmarked, shift, exact one-third steps along conditioned prefixes",
              shift, [len(s) for s in states])


def dictionary(rows, seed):
    """Hand recovered ternary tables to the older arithmetic solver."""
    from mixed_characteristic_masks_of_live_trits import affine_space, embed, hull_equations
    from local_prime_equations_for_a_first_public_prism_pair import neighborhoods

    fixed, residual = reduce_rows(rows, pins(rows))
    rng = Random(seed)
    letters = [tuple(rng.sample(r, 3)) for r in one_hot_rows(residual)]
    owner = {abs(l): i for i, r in enumerate(letters) for l in r}
    assert len(owner) == 3*len(letters)
    singleton, = {abs(l) for r in residual for l in r} - owner.keys()
    owner[singleton] = len(letters)

    def bits(i, val):
        if i == len(letters):
            return {singleton: val}
        return {abs(l): int((j == val) == (l > 0)) for j, l in enumerate(letters[i])}

    width = 1+len(letters)
    affine = []
    for scope, clauses in neighborhoods(residual):
        cells = sorted({owner[x] for x in scope})
        domains = [range(3) if i < len(letters) else range(2) for i in cells]
        pts = []
        for values in product(*domains):
            word = {x: v for i, r in zip(cells, values) for x, v in bits(i, r).items()}
            if all(any(word[abs(l)] == (l > 0) for l in r) for r in clauses):
                pts.append(values)
        affine.extend(embed(row, cells, width) for row in hull_equations(pts, 3))
    result = affine_space(affine, width, 3)
    if result is None:
        return None
    base, directions = result
    assert not directions and base[-1] in (0, 1)
    return {**fixed, **{x: v for i, r in enumerate(base) for x, v in bits(i, r).items()}}


def local_ranks():
    from mixed_characteristic_masks_of_live_trits import affine_space, hull_equations
    def vec(x):
        return tuple(int(k == x) for k in range(3))
    def dimension(pts, p):
        equations = hull_equations(pts, p)
        base, directions = affine_space(equations, len(pts[0]), p)
        return len(directions)
    for p in (2, 3):
        for value in range(3):
            rel = [vec(i) + vec(j) + vec((i+j-value) % 3)
                   for i, j in product(range(3), repeat=2)]
            assert dimension(rel, p) == (6 if p == 2 else 5)
        signed_shift = [vec(i) + vec((i+b) % 3) + (b,)
                        for i in range(3) for b in (0, 1)]
        assert dimension(signed_shift, p) == (5 if p == 2 else 4)
        for omit in product(range(3), repeat=3):
            rel = [vec(i) + vec(j) + vec(k) for i, j, k in product(range(3), repeat=3)
                   if (i, j, k) != omit]
            assert dimension(rel, p) == 6
    print("62 exact local affine dimensions on ternary, shift and one-hole tables")


def public():
    for shift in (0, 1):
        rows, goal, b = formula(9, shift, 0)
        for seed in (369, 911):
            assert dictionary(rows, seed) == goal
        assert dictionary(formula(9, shift, 0, no=True)[0], 369) is None
        assert proposal(rows, 0) is None
        for sign in (0, 1):
            accepted = proposal(rows, sign, integral=True)
            assert accepted is not None
            if (shift, sign) == (0, 0):
                field = Field(accepted.Q)
            assert accepted.Q == field.q == 1 << 38
            point = [0, 1]*19+[2]
            direction = [0]*39
            direction[1] = 1
            hit = accepted.dense(field, point, direction, 7)
            assert hit
            h = hit & -hit
            h = min(h, field.rotation(h), field.rotation(field.rotation(h)))
            triple, tie, stitch = accepted.address_rows(field, point, direction, 7, h)
            assert sum(triple) == 2 and any(tie) and tie == stitch
            print("full public labels, signed switch, mark, field symbol, row answers",
                  accepted.labels, goal[b], sign, hit, triple, tie, stitch)


def large():
    rows, goal, b = formula(27, 1, 27)
    assert len(rows) == 36484 and len(goal) == 4378
    assert read(rows, integral=True) == goal
    strict_miss(rows)
    compact = merged(rows, {b: goal[b]})
    assert len(compact) == 29194 and price_extra(compact, goal, 27, {}) == 27
    strict_miss(compact)
    print("side 27, original names and clauses, after merging",
          len(goal), len(rows), len({abs(x) for r in compact for x in r}), len(compact))


if __name__ == "__main__":
    local_ranks()
    check_scrambles()
    check_uniform()
    public()
    large()
