"""Sixty corners force another run. Fifty-six pass the first projections.

Only named restrictions and their price-preserving implications enter
the formula. Verify all positive hints in a freshly generated refutation.
"""

import os
import shutil
import subprocess
import sys
from functools import cache
from hashlib import file_digest
from itertools import combinations, product
from pathlib import Path
from tempfile import TemporaryDirectory

from check_the_price_gap_on_six_free_hall_blocks import (
    COST, MASK, WORDS, host, lift, set_bits, submasks,
)
from check_three_inversions_for_optional_joint_certificates import verify_positive_lrat


AXES = range(6)
BITS = (1, 2)
FULL = tuple(product(BITS, repeat=6))
KEEP = tuple(v for v in FULL if v[:4] != (1,)*4)
LOSS = ((1, 506), (1, 502), (2, 381))
SHADES = tuple(product(AXES, range(3)))


def classify():
    possible = {w for g in MASK for w in WORDS[g] if w.bit_count() == 4}
    assert len(possible) == 12
    for b, g in LOSS:
        assert not g & ~MASK[b] and COST[g] == 4
    classes = {w: next(j for j, (_, g) in enumerate(LOSS) if w not in WORDS[g])
               for w in sorted(possible)}
    assert all(w not in WORDS[LOSS[j][1]] for w, j in classes.items())
    print("Reports classified by a single fixed losing permission", classes)


def extends(v, s):
    return all(not a or a == b for a, b in zip(s, v, strict=True))


def triple_rows(t):
    for var in product(BITS, repeat=3):
        s = [0]*6
        for i, a in zip(t, var, strict=True):
            s[i] = a
        yield tuple(s)


def set_one(base, i, b):
    return base[:i] + (b,) + base[i+1:]


def formula():
    ids = {}
    db = []

    def key(*args):
        return ids.setdefault(args, len(ids)+1)

    def add(*row):
        db.append(row)

    def two(choices):
        for item in choices:
            add(*(x for x in choices if x != item))

    def color(v, x):
        return key('c', v, *x)

    # Multiple true colors allowed. A genuine report selects just one.
    for v in KEEP:
        add(*(color(v, x) for x in SHADES))

    @cache
    def face(s):
        z = key('high', s)
        vs = [v for v in KEEP if extends(v, s)]
        if vs:
            for label in SHADES:
                first = color(vs[0], label)
                for v in vs[1:]:
                    add(-z, -color(v, label), first)
                    add(-z, color(v, label), -first)
        return z, vs

    for t in combinations(AXES, 3):
        charts = list(triple_rows(t))
        two([face(s)[0] for s in charts])
        for i in AXES:
            if i in t:
                continue
            for j, (b, _) in enumerate(LOSS):
                kept = []
                for base in charts:
                    s = set_one(base, i, b)
                    z, vs = face(s)
                    w = key('after', s, i, j)
                    add(-w, z)
                    if vs:
                        add(-w, -color(vs[0], (i, j)))
                    kept.append(w)
                two(kept)
    return len(ids), db


def refutation(emit_only):
    variables, db = formula()
    assert (variables, len(db)) == (2920, 65768)
    with TemporaryDirectory() as directory:
        path = Path(directory)/'corner.cnf'
        proof = Path(directory)/'corner.lrat'
        with path.open('w') as f:
            print('p cnf', variables, len(db), file=f)
            for row in db:
                print(*row, 0, file=f)
        with path.open('rb') as f:
            digest = file_digest(f, 'sha256').hexdigest()
        print("Variables, clauses, SHA-256", variables, len(db), digest, flush=True)
        assert digest == '26a27eb6be6b9770b2603b1e35ea164e9360926b124a16ce48a465d4706631b2'
        if emit_only:
            return
        bundled = Path.home()/'.elan/toolchains/leanprover--lean4---v4.19.0/bin/cadical'
        engine = os.environ.get('CADICAL') or str(bundled if bundled.exists() else 'cadical')
        result = subprocess.run([shutil.which(engine) or engine, '--plain', '-q', '--lrat',
                                 '--no-binary', str(path), str(proof)], stdout=subprocess.DEVNULL)
        assert result.returncode == 20
        with proof.open() as src:
            counts = verify_positive_lrat(db, src)
        print("Independent RUP additions and hints", *counts)


def control():
    # Omit all extensions of 111 instead of 1111. The two numbers
    # in the string are actual block tags, with local name 46 in both.
    code = '--------20202200' '2020220020202200' '0000000000000000' '2000220000000000'
    table = {x: int(c) for x, c in zip(FULL, code, strict=True) if c != '-'}
    assert len(table) == 56 and set(table) == {x for x in FULL if x[:3] != (1,)*3}
    legal = host([3]*6)
    for x, tag in table.items():
        word = lift(18, 3*tag, 3, 46)
        gs = tuple(MASK[j] for j in x)
        assert word.bit_count() == 19
        assert all(legal(gs, a, b) for a, b in combinations(set_bits(word), 2))

    def uniform(s, i=None, g=None):
        used = {tag for x, tag in table.items() if extends(x, s)}
        return len(used) <= 1 and (i not in used or 46 in WORDS[g])

    # Retain two cylinders on every pair after the original omission of 1111.
    for pair in combinations(range(5), 2):
        assert sum(all(x in table for x in KEEP if (x[pair[0]], x[pair[1]]) == (a, b))
                   for a, b in product(BITS, repeat=2)) >= 2
    total = 0
    for t in combinations(AXES, 3):
        rows = list(triple_rows(t))
        assert sum(map(uniform, rows)) >= 2
        for i in set(AXES)-set(t):
            for b in BITS:
                for g in submasks(MASK[b]):
                    if COST[g] == 4:
                        assert sum(uniform(set_one(s, i, b), i, g) for s in rows) >= 2
                        total += 1
    print("Actual local table, all fixed-symbol price-four continuations", len(table), total)
    return table


def departures(table):
    mixed = []
    for p in product(range(3), repeat=6):
        if len({tag for v, tag in table.items() if extends(v, p)}) > 1:
            mixed.append(p)
    assert len(mixed) == 318
    tests = 0
    for o in FULL:
        groups = [{s for s in mixed if s[i] and s[i] != o[i]} for i in AXES]
        reached = groups[0].copy()
        for _ in AXES:
            for g in groups:
                if g & reached:
                    reached.update(g)
        assert all(g & reached for g in groups)
        for i, b in product(AXES, BITS):
            inside = [s for s in reached if s[i] == b]
            assert any({s[j] for s in inside} >= {1, 2} for j in AXES)
            tests += 1
    print("Mixed intersections, orientations, local exclusions", len(mixed), len(FULL), tests)


if __name__ == '__main__':
    if not __debug__ or sys.argv[1:] not in ([], ['--emit-only']):
        raise SystemExit("Enable assertions and use at most --emit-only.")
    classify()
    departures(control())
    refutation('--emit-only' in sys.argv)
