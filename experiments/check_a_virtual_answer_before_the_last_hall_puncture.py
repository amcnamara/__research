"""Any paid extension supplies the actual level-26 name on a high face.

Virtual names enforce equality even on the omitted extensions. A face
with no paid extension has no exclusion at all. Verify the resulting
positive-hint LRAT against a fresh reconstruction of the formula.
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

from check_one_missing_prefix_on_six_aligned_hall_pairs import (
    AXES, BITS, FULL, KEEP, LOSS, MASK, SHADES, COST, WORDS, classify,
    extends, host, lift, set_bits, set_one, submasks, triple_rows,
)
from check_three_inversions_for_optional_joint_certificates import verify_positive_lrat


def formula():
    ids = {}
    clauses = []

    def var(*args):
        return ids.setdefault(args, len(ids)+1)

    def add(*terms):
        clauses.append(terms)

    def two(witnesses):
        for skip in witnesses:
            add(*(w for w in witnesses if w != skip))

    def label(v, c):
        return var('label', v, *c)

    def paid(v):
        return var('paid', v[:5])

    for v in KEEP:
        add(*(label(v, c) for c in SHADES))
    assert len(KEEP) == 60 and len({paid(v) for v in KEEP}) == 30
    for i, j in combinations(range(5), 2):
        choices = []
        for a, b in product(BITS, repeat=2):
            z = var('paid on', i, j, a, b)
            choices.append(z)
            for v in KEEP[::2]:
                if (v[i], v[j]) == (a, b):
                    add(-z, paid(v))
        add(*choices)

    @cache
    def equal(s):
        z = var('equal', s)
        vs = [v for v in KEEP if extends(v, s)]
        for c in SHADES:
            for v in vs[1:]:
                add(-z, -label(v, c), label(vs[0], c))
                add(-z, label(v, c), -label(vs[0], c))
        return z, vs

    # Assignment h is witnessed by the true partial input with
    # unspecified positions at the common double deletion. Paid
    # variables occur only in the prefix cover and in loss exclusions.
    for t in combinations(AXES, 3):
        profiles = list(triple_rows(t))
        two([equal(s)[0] for s in profiles])
        for i in AXES:
            if i in t:
                continue
            for j, (b, _) in enumerate(LOSS):
                witnesses = []
                for u in profiles:
                    s = set_one(u, i, b)
                    z, vs = equal(s)
                    h = var('held after loss', s, i, j)
                    for v in vs:
                        add(-h, -paid(v), -label(vs[0], (i, j)))
                    add(-h, z)
                    witnesses.append(h)
                two(witnesses)
    return len(ids), clauses


def refute(emit_only):
    n, db = formula()
    assert (n, len(db)) == (2990, 69966)
    with TemporaryDirectory() as directory:
        path = Path(directory)/'virtual.cnf'
        proof = Path(directory)/'virtual.lrat'
        with path.open('w') as f:
            print('p cnf', n, len(db), file=f)
            for row in db:
                print(*row, 0, file=f)
        with path.open('rb') as f:
            digest = file_digest(f, 'sha256').hexdigest()
        print('Variables, clauses and digest', n, len(db), digest, flush=True)
        assert digest == '4cedf4e8dce168d473b71152a046c8208cd4917401473ab08cc7ab352634eca6'
        if emit_only:
            return
        bundled = Path.home()/'.elan/toolchains/leanprover--lean4---v4.19.0/bin/cadical'
        engine = os.environ.get('CADICAL') or str(bundled if bundled.exists() else 'cadical')
        result = subprocess.run([shutil.which(engine) or engine, '--plain', '-q', '--lrat',
                                 '--no-binary', str(path), str(proof)], stdout=subprocess.DEVNULL)
        assert result.returncode == 20
        with proof.open() as src:
            steps = verify_positive_lrat(db, src)
        print('Independently verified RUP additions and hints', *steps)


def mixed_control():
    # This table gives legal nineteen-name answers on a minimal paid set.
    # Omitted corners are not reports. Use only tag zero and its favorites.
    code = '------01------011101--01110100010000--00000000000000000000000000'
    table = {v: (46, 54)[int(c)] for v, c in zip(FULL, code, strict=True) if c != '-'}
    assert len(table) == 48
    assert sum(1 << i for i, v in enumerate(FULL[::2]) if v not in table) == 263287
    assert all((v in table) == (v[:5]+(1,) in table) for v in FULL)
    for i, j in combinations(range(5), 2):
        assert any(all(v in table for v in KEEP if (v[i], v[j]) == (a, b))
                   for a, b in product(BITS, repeat=2))

    # Intersect any compatible collection of terminals. Whenever the
    # different values meet, use 54 and pay a drop. Extend the same
    # rule through a price-four restriction at tag zero.
    legal = host([3]*6)
    lifted = {w: lift(18, 0, 3, w) for w in (46, 54)}
    families = {}
    mixed = []
    for s in product(range(3), repeat=6):
        labels = {w for v, w in table.items() if extends(v, s)}
        if labels:
            families[s] = labels
            if len(labels) == 2:
                mixed.append(s)
    assert len(mixed) == 224 and all(s[0] != 2 for s in mixed)
    tail = tuple(sorted({g for m in MASK for g in submasks(m) if COST[g] == 4}))
    positions = {}
    for g in tail:
        typ = next(b for b in (0, 1, 2) if not g & ~MASK[b])
        for s, labels in families.items():
            if s[0] != typ:
                continue
            gs = (g,) + tuple(MASK[b] for b in s[1:])
            name = min(labels)
            rank, w = (26, name) if len(labels) == 1 and name in WORDS[g] else (25, 54)
            assert w in WORDS[g] and lifted[w].bit_count() == 19
            assert all(legal(gs, a, b) for a, b in combinations(set_bits(lifted[w]), 2))
            positions[gs] = rank, w
    checked = drops = 0
    for gs, (rank, w) in positions.items():
        down = [[h for h in tail if not h & ~gs[0]]]
        down += [[h for h in MASK if not h & ~g] for g in gs[1:]]
        for child in product(*down):
            cost, word = positions[child]
            assert cost + int(w != word) <= rank
            drops += w != word
            checked += 1

    # At least two assignments per triple, including each possible
    # price-four restriction at any fixed position.
    def compatible(s, i=None, g=None):
        labels = families.get(s, set())
        return len(labels) <= 1 and (i != 0 or labels <= WORDS[g])
    tests = 0
    for t in combinations(AXES, 3):
        rows = list(triple_rows(t))
        assert sum(map(compatible, rows)) >= 2
        for i in set(AXES)-set(t):
            for b in BITS:
                for g in submasks(MASK[b]):
                    if COST[g] == 4:
                        assert sum(compatible(set_one(s, i, b), i, g) for s in rows) >= 2
                        tests += 1
    print('Paid, mixed, positions, comparisons, changed, fixed tests',
          len(table), len(mixed), len(positions), checked, drops, tests)

    # Two level-26 inputs with opposite names, each below an earlier
    # intersection of one unpaid and one paid prefix.
    for w in (46, 54):
        good = next(s for s, labels in families.items() if labels == {w} and
                    any(v not in table and extends(v, s) for v in KEEP))
        paid = next(v for v in table if extends(v, good))
        unpaid = next(v for v in KEEP if v not in table and extends(v, good))
        assert positions[tuple(MASK[b] for b in good)] == (26, w)
        print('Conflict at', good, w, paid[:5], unpaid[:5])


if __name__ == '__main__':
    if not __debug__ or sys.argv[1:] not in ([], ['--emit-only']):
        raise SystemExit('Enable assertions and use at most --emit-only.')
    classify()
    mixed_control()
    refute('--emit-only' in sys.argv)
