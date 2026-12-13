"""Every extension on the actual labelled double split, including absent names.

The direct counter sees only three incidence lists and a tap. It learns
neither the chart nor the branch structure. A second check pulls each
selection through the saved permutations and the two service split maps.
This test stops before the buffered spin and clause layers.
"""
from collections import Counter
from itertools import combinations, product
from os import environ
from pathlib import Path
from random import Random
from subprocess import PIPE, run
from tempfile import TemporaryDirectory
from types import SimpleNamespace

from branching_on_components_of_a_received_signed_prism_guard import ComponentPair
from check_both_physical_signs_of_the_guarded_prism_replacement import two_taps
from check_three_inversions_for_optional_joint_certificates import verify_positive_lrat


BASE = ((1, 2, 3), (-1, -2, -3), (1, -2, 4), (-1, 2, 5), (1, 4), (-1, 6))
FIXED = BASE + ((-1,), (-2,), (3,), (4,))
NESTED = ((1, 2, 3, 4), (1, -2, -3, -4), (-1, 2, 3, 5), (-1, -2, -3, -5),
          (1, 4), (1, 4), (-1, 5), (-1, 5))


def fano(flip):
    return tuple(tuple(sign*(1+(i+j) % 7)*(-1 if flip and i == j == 0 else 1)
                       for j in (0, 1, 3))
                 for i in range(7) for sign in (-1, 1))


def covers(triples, totals):
    """Recover all labelled exact covers, then replay a RUP proof of exhaustion."""
    m = len(triples)
    assert m % 3 == 0
    n = m//3
    rows = [[] for _ in range(m)]
    for label, triple in enumerate(triples, 1):
        assert len(triple) == 3 and all(0 <= i < n for i in triple)
        for j, slot in enumerate(triple):
            rows[j*n+slot].append(label)
    clauses = []
    for choices in rows:
        assert len(set(choices)) == len(choices) == 3
        clauses.append(tuple(choices))
        clauses.extend((-a, -b) for a, b in combinations(choices, 2))
    cadical = environ.get('CADICAL', Path.home()/'.elan/toolchains/leanprover--lean4---v4.19.0/bin/cadical')
    with TemporaryDirectory() as work:
        file = Path(work)/'incidence.cnf'
        proof = Path(work)/'still_open.lrat'
        result = []
        while True:
            file.write_text(f'p cnf {m} {len(clauses)}\n' +
                            ''.join(' '.join(map(str, clause))+' 0\n' for clause in clauses))
            proc = run([cadical, '--plain', '-q', '--lrat', '--no-binary', file, proof],
                       text=True, stdout=PIPE)
            if proc.returncode == 20:
                with proof.open() as lines:
                    additions, hints = verify_positive_lrat(clauses, lines)
                totals.update(exhaustions=1, additions=additions, hints=hints)
                return result
            assert proc.returncode == 10, proc.stdout
            use = {int(x) for row in proc.stdout.splitlines() if row.startswith('v ')
                   for x in row.split()[1:] if int(x) > 0}
            assert len(use) == n and min(use) >= 1 and max(use) <= m
            assert all(len(use.intersection(row)) == 1 for row in rows)
            sel = tuple(x-1 for x in sorted(use))
            assert sel not in result
            result.append(sel)
            clauses.append(tuple(-x for x in sorted(use)))


def received(n, cnf, pad, inverted, rng):
    program, old, rows, order = two_taps(n, cnf, pad, inverted)
    count = program.m
    target = program.successor
    ids = list(range(count))
    rng.shuffle(ids)
    triples = tuple((i//3, (target[i]-count)//3, (target[target[i]]-2*count)//3)
                    for i in ids)
    assert all(target[target[target[i]]] == i for i in ids)
    tap = ids.index(1-int(inverted))
    rec = SimpleNamespace(triples=triples, marker=tap, inverted=inverted)

    def read(sel):
        active = {order[ids[i]//3][ids[i] % 3] for i in sel}
        values = {}
        for j, row in enumerate(rows):
            for slot, name in enumerate(row):
                bit = int(9*j+3*slot+1 in active)
                assert values.setdefault(name, bit) == bit
        assert all(values[a] != values[b] for a, b in old.source.complement.items())
        marked = (tap in sel) ^ inverted
        assert marked == values[old.source.old.marker]
        return marked, tuple(values[i+1] for i in range(n+pad))

    return rec, read


def truth(n, cnf):
    return {u for u in product((0, 1), repeat=n)
            if all(any(u[abs(x)-1] == (x > 0) for x in c) for c in cnf)}


def weight(i, v):
    return 1 << (v << (i-1))


def forest_code(forest, ambient, pins, drop=False):
    """Read off the exact primary support with integer products, on tiny instances only."""
    if forest is None:
        return 0
    unused = set(ambient)
    code = 1
    for node in forest:
        assert unused.issuperset(node.names)
        unused.difference_update(node.names)
        x = node.split
        if x is None:
            value = 0
            for bits in product((0, 1), repeat=len(node.names)):
                word = dict(zip(node.names, bits, strict=True))
                if any(word[i] != pins.get(i, word[i]) for i in word):
                    continue
                if all(any(word[abs(l)] == (l > 0) for l in row) for row in node.rows):
                    value += 1 << sum(b << (i-1) for i, b in word.items())
        else:
            value = sum(weight(x, b)*forest_code(node.children[b], set(node.names)-{x}, pins, drop)
                        for b in (0, 1) if pins.get(x, b) == b)
        code *= value
    for i in unused:
        if i in pins:
            code *= weight(i, pins[i])
        elif not drop:
            code *= 1 + weight(i, 1)
    return code


def pinned(solver, truth_set, totals):
    """Reuse the exact acquired object for all 3^n pin requests in a scrambled order."""
    n = solver.g.n
    partial = list(product((-1, 0, 1), repeat=n))
    Random(123451+n).shuffle(partial)
    answers = {}
    for pattern in partial:
        pins = {i: x for i, x in enumerate(pattern, 1) if x >= 0}
        answer = solver.other.solve(pins)
        possible = {u for u in truth_set if all(u[i-1] == v for i, v in pins.items())}
        assert answer in possible if possible else answer is None
        code = forest_code(solver.other.roots, range(1, n+1), pins)
        assert code == sum(1 << sum(b << j for j, b in enumerate(w)) for w in possible)
        answers[pattern] = answer
        totals.update(pins=1, infeasible=int(answer is None))
    # Split the unpinned coordinates anew, using the stored answers only
    # as decisions and no declared child weights. Compare full multiplicity.
    lists = {}
    for pattern in sorted(partial, key=lambda x: x.count(-1)):
        if answers[pattern] is None:
            words = Counter()
        elif -1 not in pattern:
            words = Counter([pattern])
        else:
            j = pattern.index(-1)
            words = sum((lists[pattern[:j]+(v,)+pattern[j+1:]] for v in (0, 1)), Counter())
        expected = Counter(w for w in truth_set if all(t < 0 or t == b
                           for t, b in zip(pattern, w, strict=True)))
        assert words == expected
        lists[pattern] = words
        totals.update(restricted_words=words.total())


def inspect(n, cnf, pad, inverted, seed, totals, refuse=False):
    rec, read = received(n, cnf, pad, inverted, Random(seed))
    exact = covers(rec.triples, totals)
    direct = Counter(read(sel) for sel in exact)
    expected = truth(n+pad, cnf)
    assert direct == Counter([(False, (0,)*(n+pad)), *((True, x) for x in expected)])
    totals.update(service_labels=len(rec.triples), direct_covers=len(exact))
    try:
        entry = ComponentPair(rec)
    except ValueError as why:
        assert refuse and 'no balanced variable' in str(why), why
        totals.update(declines=1)
        return len(rec.triples), len(expected), None
    assert not refuse
    assert entry.g.n == n+pad
    assert Counter(entry.other.inputs()) == Counter(expected)
    marked = list(entry.selected())
    assert Counter([entry.g.lift(entry.g.default), *marked]) == Counter(exact)
    assert all(read(sel)[0] for sel in marked)
    for w in expected:
        assert read(entry.g.lift(entry.g.complete(w))) == (True, w)
    pinned(entry, expected, totals)
    totals.update(accepted=1, marked=len(marked))
    return len(rec.triples), len(expected), entry


def check_fano():
    for changed in (False, True):
        rows = fano(changed)
        for pin in range(1, 8):
            keep = [{abs(x) for x in row} for row in rows if all(abs(x) != pin for x in row)]
            assert len(keep) == 8 and all(a & b for a, b in combinations(keep, 2))
            assert len(set.union(*keep)) == 6
        assert len(truth(7, rows)) == 10*changed


def permuted(n, rows, seed):
    rng = Random(seed)
    names = list(range(1, n+1))
    rng.shuffle(names)
    signs = [x*rng.choice((-1, 1)) for x in names]
    result = [[signs[abs(x)-1]*(1 if x > 0 else -1) for x in row] for row in rows]
    for row in result:
        rng.shuffle(row)
    rng.shuffle(result)
    return tuple(tuple(row) for row in result)


def main():
    check_fano()
    totals = Counter()
    cases = [
        (6, BASE, 0, 20),
        (6, FIXED+((4,),), 0, 4),
        (6, FIXED+((-4,),), 0, 0),
        (5, NESTED, 0, 12),
        (6, BASE+((-1, 2, 5), (1, -1, 4)), 1, 40),
        (7, fano(False), 0, 0),
        (7, fano(True), 0, 10),
    ]
    for i, (n, source, pad, marks) in enumerate(cases):
        results = []
        for changed, inv in product((False, True), repeat=2):
            cnf = permuted(n, source, 1009+i) if changed else source
            size, observed, entry = inspect(n, cnf, pad, inv, 32009+i+200*inv+400*changed,
                                            totals, refuse=i >= 5)
            assert observed == marks
            results.append((size, observed, 'decline' if not entry else entry.other.stats['depth']))
            if changed:
                continue
            if i == 0:
                root, = entry.other.roots
                assert root.split == 1
                assert [[sorted(v.names) for v in f] for f in root.children] == [
                    [[2, 3, 4]], [[6], [2, 3, 5]]]
                assert entry.other.solve({1: 0, 4: 0}) is None
                assert Counter(w[0] for w in entry.other.inputs()) == {0: 12, 1: 8}
            if i in (1, 2):
                assert size == 1224
                if i == 1:
                    assert forest_code(entry.other.roots, range(1, 7), {}).bit_count() == 4
                    assert forest_code(entry.other.roots, range(1, 7), {}, drop=True).bit_count() == 1
            if i == 3:
                root, = entry.other.roots
                assert root.split == 1 and [p[0].split for p in root.children] == [4, 5]
                assert all(p[0].children[0] is None for p in root.children)
        print('Control', i, 'labels, marks, decision depth', results, flush=True)
    assert totals['restricted_words'] == sum(4*(1 << (n+pad))*marks
                                            for n, _, pad, marks in cases[:5])
    print('Audit totals', sorted(totals.items()))


if __name__ == '__main__':
    main()
