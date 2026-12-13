"""Classify the four-by-four corner reports of all optimal two-block tables."""

from itertools import combinations, product
from os import environ
from pathlib import Path
from subprocess import DEVNULL, run
from tempfile import TemporaryDirectory

from check_hall_reports_with_a_universal_row_and_one_switch import measured_game, cores
from check_three_changes_of_block_in_eleven_hall_runs import AXIS, CYCLE, SHORT, decode
from check_three_inversions_for_optional_joint_certificates import verify_positive_lrat

# Different C4 vertex names correspond to different missing permissions.
HOLES = [AXIS ^ (1 << e) for e in CYCLE]
A = HOLES + [0, 292, 381, 432, 436, 439, 448, 471, 485, 496, 500, 501, 502, 505, 508]
B = HOLES + [446, 493, 506, 508]


def game():
    need, menu, price = measured_game(3, AXIS)
    assert len(need) == 22 and price[AXIS] == 5
    peak = [AXIS ^ (1 << i) for i in range(9)]
    favorite = [63 ^ (1 << (i//3)) ^ (8 << (i % 3)) for i in range(9)]
    assert len(set(favorite)) == 9
    for i, x in enumerate(peak):
        assert price[x] == 4 and cores(x, menu, price) == {favorite[i]}
    for i, j in combinations(range(9), 2):
        assert price[peak[i] & peak[j]] == (4 if i//3 == j//3 or i % 3 == j % 3 else 3)
    for r in need.values():
        positions = [(e//3, e % 3) for e in range(9) if r >> e & 1]
        rows, cols = map(set, zip(*positions))
        assert max(len(rows), len(cols)) == 3 or len(rows) == len(cols) == 2
    return menu, price, [favorite[i] for i in CYCLE]


def covers(n):
    return [tuple(i for i in range(n) if mask >> i & 1)
            for mask in range(1 << n)
            if all((mask >> i | mask >> ((i+1) % n)) & 1 for i in range(n))]


def shapes(m, n):
    """Select all high vertical and horizontal meets, with prefix pruning.

    An entry (points, rows, columns) stores one component as three masks.
    Rows label horizontal edges, columns label vertical edges.
    """
    options = []
    for k in range(max(m, n)):
        if k < m:
            options.append([[(1 << (n*k+j) | 1 << (n*((k+1) % m)+j), 0, 1 << j)
                             for j in side] for side in covers(n)])
        if k < n:
            options.append([[(1 << (n*i+k) | 1 << (n*i+(k+1) % n), 1 << i, 0)
                             for i in side] for side in covers(m)])

    def add(components, edges):
        for v, r, c in edges:
            separate = []
            for u, s, t in components:
                if v & u:
                    v, r, c = v | u, r | s, c | t
                else:
                    separate.append((u, s, t))
            if min(r.bit_count(), c.bit_count()) >= 2:
                return None
            components = [*separate, (v, r, c)]
        return components

    def extend(k, components, count):
        if k == len(options):
            assert count == 16 and len(components) == 2 and m == n == 4
            labels = [0]*16
            for v, r, c in components:
                assert v.bit_count() == 8 and min(r.bit_count(), c.bit_count()) == 1
                assert max(r.bit_count(), c.bit_count()) >= 2
                label = r.bit_length() if r.bit_count() == 1 else -c.bit_length()
                for h in range(16):
                    if v >> h & 1:
                        assert not labels[h]
                        labels[h] = label
            yield tuple(labels)
        else:
            for edges in options[k]:
                result = add(components, edges)
                if result is not None:
                    yield from extend(k+1, result, count+len(edges))

    return list(extend(0, [], 0))


def patterns(reversed_phase):
    found = set()
    for transpose, start, offset in product(range(2), repeat=3):
        def value(i, j):
            if transpose:
                i, j = j, i
            r = (i-start) % 4
            if r % 2:
                r = 2*((j+offset+int(r == 3 and reversed_phase)) % 2)
            return (-1 if transpose else 1)*(1+start+r)
        found.add(tuple(value(i, j) for i in range(4) for j in range(4)))
    assert len(found) == 8
    return found


def links(axis):
    return {x: [y for y in axis if y < x and not (y & ~x)
                and not any(y < z < x and not (y & ~z or z & ~x) for z in axis)]
            for x in axis}


def clauses(menu, price, favorites, reverse):
    """No slack cap apart from the earned 9. Arbitrary voluntary changes."""
    assert len(set(A)) == 19 and len(set(B)) == 8
    lower, upper = links(A), links(B)
    db = [(1,)]
    total = 1

    def new():
        nonlocal total
        total += 1
        return total

    answers, levels = {}, {}
    small = {x: sorted(w for w in menu[x] if w.bit_count() == 4) for x in menu}
    points = sorted(product(A, B))
    for x, y in points:
        m = x, y
        floor = price[x] + price[y]
        assert 1 <= floor <= 8
        levels[m] = [1]*(floor+1) + [new() for _ in range(floor, 9)] + [-1]
        choices = small[x] + [-w for w in small[y]]
        answers[m] = {w: new() for w in choices}
        db.append(tuple(answers[m].values()))
        db.extend((-s, -t) for s, t in combinations(answers[m].values(), 2))
        db.extend((levels[m][k-1], -levels[m][k]) for k in range(floor+2, 10))
        if x in HOLES and y in HOLES:
            i, j = HOLES.index(x), HOLES.index(y)
            index = i if i % 2 == 0 else 2*((j+int(i == 3 and reverse)) % 2)
            db.append((answers[m][favorites[index]],))
        children = [(z, y) for z in lower[x]] + [(x, z) for z in upper[y]]
        for h in children:
            strict = new()
            for w, var in answers[m].items():
                same = (answers[h][w],) if w in answers[h] else ()
                db.append((strict, -var, *same))
            for i in range(floor, 10):
                if i > floor:
                    db.append((levels[m][i], -levels[h][i]))
                db.append((levels[m][i+1], -levels[h][i], -strict))
    return total, db


def signed_control(menu, price, fav):
    # Check the satisfiable version by restriction of a complete selector,
    # including the exact CNF, with no decisions about high meets supplied.
    table = decode(SHORT, False)
    lower, upper = links(A), links(B)
    _, db = clauses(menu, price, fav, False)
    tape = [True]  # Variable 1
    rank = {}
    for x, y in sorted(product(A, B)):
        m = x, y
        w = table[x + 512*y]
        assert (w & 455).bit_count() >= 3
        local = ((w & 7) | (w >> 3 & 56) if (w & 455).bit_count() == 4
                 else -((w >> 3 & 7) | (w >> 6 & 56)))
        children = [(z, y) for z in lower[x]] + [(x, z) for z in upper[y]]
        changed = [w != table[a + 512*b] for a, b in children]
        floor = price[x]+price[y]
        rank[m] = max([floor] + [rank[h]+d for h, d in zip(children, changed, strict=True)])
        assert rank[m] <= 9
        tape.extend(rank[m] >= k for k in range(floor+1, 10))
        for z, sign in [(x, 1), (y, -1)]:
            tape.extend(local == sign*t for t in sorted(menu[z]) if t.bit_count() == 4)
        tape.extend(changed)
    assert all(any(tape[abs(lit)-1] == (lit > 0) for lit in row) for row in db)


def main():
    menu, price, fav = game()
    assert fav == [54, 46, 45, 53]
    for m, n in [(3, 3), (3, 4), (4, 3), (4, 4)]:
        candidates = shapes(m, n)
        print('High shapes', m, n, len(candidates))
        if m == n == 4:
            assert len(candidates) == 16 and set(candidates) == patterns(False) | patterns(True)
        else:
            assert not candidates
    signed_control(menu, price, fav)
    n, db = clauses(menu, price, fav, True)
    assert (n, len(db)) == (2519, 17887)
    default = Path.home()/'.elan/toolchains/leanprover--lean4---v4.19.0/bin/cadical'
    solver = environ.get('CADICAL', str(default))
    with TemporaryDirectory() as work:
        file = Path(work)/'opposite.cnf'
        proof = Path(work)/'opposite.lrat'
        file.write_text(f'p cnf {n} {len(db)}\n' +
                        ''.join(' '.join(map(str, row)) + ' 0\n' for row in db))
        result = run([solver, '--plain', '--lrat', '--no-binary', file, proof], stdout=DEVNULL)
        assert result.returncode == 20
        with proof.open() as lines:
            print('Reversed phase', n, len(db), 'RUP additions, hints',
                  *verify_positive_lrat(db, lines))


if __name__ == '__main__':
    main()
