"""Exact controls for positive whole-clause replication and preferred pair signs."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
from random import Random
import re
import shutil
import subprocess


PAIRS = ((0, 1), (0, 2), (1, 2))
DESIGNATED = (2, 2, 0, 0, 1, 0, 0, 1, 2, 1)
WEIGHTS = (1, 2, 1, 2, 3, 3, 1, 2, 1, 3)


def block(sites):
    rows = []
    for sites3, q in zip(combinations(sites, 3), DESIGNATED):
        rows.append(tuple(a if j in PAIRS[q] else -a for j, a in enumerate(sites3)))
    return rows


def pair_data(rows):
    terms = defaultdict(list)
    for i, row in enumerate(rows):
        assert len({abs(x) for x in row}) == 3
        for a, b in combinations(row, 2):
            edge = tuple(sorted((abs(a), abs(b))))
            terms[edge].append((i, 1 if a * b > 0 else -1))
    return terms


def aggregate(terms, weights):
    return {edge: sum(w * weights[i] for i, w in reps) for edge, reps in terms.items()}


def loss(row, x):
    return len({x[abs(a)] * (1 if a > 0 else -1) for a in row}) == 1


def solve_signs(edges, sites):
    adj = defaultdict(list)
    for (a, b), coefficient in edges.items():
        if coefficient:
            p = -1 if coefficient > 0 else 1
            adj[a].append((b, p))
            adj[b].append((a, p))
    out = {}
    components = 0
    for v in sorted(sites):
        if v in out:
            continue
        components += 1
        out[v] = 1
        todo = [v]
        for a in todo:
            for b, p in adj[a]:
                if b in out:
                    if out[b] != p * out[a]:
                        return None, components
                else:
                    out[b] = p * out[a]
                    todo.append(b)
    return out, components


def parse_values(output):
    tokens = iter(re.findall(r'\(|\)|[^()\s]+', output))

    def expr(tok):
        if tok != '(':
            return tok
        ret = []
        for t in tokens:
            if t == ')':
                return ret
            ret.append(expr(t))
        raise ValueError("unclosed value")

    def rational(val):
        if isinstance(val, str):
            return Fraction(val)
        op, a, b = val
        assert op == '/'
        return rational(a) / rational(b)

    assert next(tokens) == 'sat'
    return [rational(val) for _, val in expr(next(tokens))]


def rational_lp(rows, required):
    # The finite checker may use Z3's rational linear arithmetic implementation.
    if not shutil.which("z3"):
        return None, "unavailable"
    terms = pair_data(rows)
    names = [f'w{i}' for i in range(len(rows))]
    lines = ['(set-logic QF_LRA)', '(set-option :produce-models true)']
    for i, name in enumerate(names):
        lines += [f'(declare-const {name} Real)', f'(assert (>= {name} {int(i in required)}))']
    bounds = []
    for k, reps in enumerate(terms.values()):
        t = f'u{k}'
        bounds.append(t)
        form = '(+ ' + ' '.join(names[i] if s == 1 else f'(- {names[i]})' for i, s in reps) + ')'
        lines += [f'(declare-const {t} Real)', f'(assert (>= {t} {form}))',
                  f'(assert (>= {t} (- {form})))']
    lines += [f'(assert (<= (+ {" ".join(bounds)}) (+ {" ".join(names)})))',
              '(check-sat)', f'(get-value ({" ".join(names)}))']
    run = subprocess.run(['z3', '-in'], input='\n'.join(lines), text=True, capture_output=True)
    if run.stdout.startswith('unsat\n'):
        return None, 'unsat'
    run.check_returncode()
    weights = parse_values(run.stdout)
    assert all(w >= int(i in required) for i, w in enumerate(weights))
    assert sum(map(abs, aggregate(terms, weights).values())) <= sum(weights)
    return weights, 'sat'


def weighted_identity(rows, weights):
    terms = pair_data(rows)
    edges = aggregate(terms, weights)
    sites = sorted({v for pair in terms for v in pair})
    k = sum(map(abs, edges.values())) - sum(weights)
    magnitudes = sorted(abs(w) for w in edges.values() if w)
    prefix = 0
    for j in range(1, 1 + len(magnitudes)):
        if 2 * sum(magnitudes[:j]) <= k:
            prefix = j
    best = len(edges) + 1
    passing = []
    for bits in product((-1, 1), repeat=len(sites)):
        x = dict(zip(sites, bits))
        bad = [abs(w) for (a, b), w in edges.items() if w * x[a] * x[b] > 0]
        weighted = sum(w for row, w in zip(rows, weights) if loss(row, x))
        assert 4 * weighted == -k + 2 * sum(bad)
        best = min(best, len(bad))
        if not any(loss(row, x) for row in rows):
            assert len(bad) <= prefix
            passing.append(x)
    return best, passing


def small_cases(rng):
    rows = block(range(1, 6))
    terms = pair_data(rows)
    assert [aggregate(terms, WEIGHTS)[p] for p in sorted(terms)] == [-2,-2,-1,-1,0,0,0,-6,-2,-5]
    assert weighted_identity(rows, [1] * 10)[0] == 1
    best, passing = weighted_identity(rows, WEIGHTS)
    assert best == 0 and len(passing) == 2
    for _ in range(120):
        n = rng.randrange(3, 9)
        rows2 = [tuple(v * rng.choice((-1, 1)) for v in rng.sample(range(1, n + 1), 3))
                 for _ in range(rng.randint(1, 12))]
        weights = [Fraction(rng.randint(1, 7), rng.randint(1, 3)) for _ in rows2]
        weighted_identity(rows2, weights)
    # A supported balanced block and one pair-linear residual on an old site.
    partial = rows + [(1, 6, -7)]
    assert weighted_identity(partial, [*WEIGHTS, 0])[0] == 0
    _, full = rational_lp(partial, set(range(len(partial))))
    if full != "unavailable":
        assert full == "unsat"
        weights, status = rational_lp(partial, set(range(10)))
        assert status == "sat" and weights[-1] == 0
        _, state = rational_lp(partial, {10})
        assert state == "unsat"
    # Every orientation on one scope is forbidden, so strictly negative slack
    # gives an actual NO with zero aggregate at positive weights.
    no = [(1, 2, 3), (-1, 2, 3), (1, -2, 3), (1, 2, -3)]
    assert all(w == 0 for w in aggregate(pair_data(no), [1]*4).values())
    assert not weighted_identity(no, [1]*4)[1]


def coupled(rng):
    n = 12
    edges = sorted({tuple(sorted((a, (a+d) % n))) for a in range(n) for d in (1,2,n//2)})
    ids = list(range(1, len(edges)+1))
    rng.shuffle(ids)
    switch = {i: rng.choice((-1, 1)) for i in ids}
    records = []
    for a in range(n):
        neighborhood = [v for e, v in zip(edges, ids) if a in e]
        rng.shuffle(neighborhood)
        assert len(neighborhood) == 5
        for row, weight in zip(block(neighborhood), WEIGHTS):
            phase = rng.choice((-1, 1))
            switched = tuple(v * switch[abs(v)] * phase for v in row)
            records.append((switched, weight))
    rng.shuffle(records)
    rows, construction = zip(*records)
    assert len({frozenset(map(abs, row)) for row in rows}) == len(rows)
    assert set(Counter(abs(v) for row in rows for v in row).values()) == {12}
    terms = pair_data(rows)
    assert solve_signs(aggregate(terms, [1]*len(rows)), ids)[0] is None
    weights, status = rational_lp(rows, set(range(len(rows))))
    if status == "unavailable":
        weights = construction
    else:
        assert status == "sat"
    x, comps = solve_signs(aggregate(terms, weights), ids)
    assert comps == 1 and all(not loss(row, x) for row in rows)
    assert len({x[i] * switch[i] for i in ids}) == 1
    # The certificate supplies an actual opposite signed edge per printed row.
    for row in rows:
        assert any(x[abs(a)] * x[abs(b)] * a * b < 0 for a, b in combinations(row, 2))
    print(f"{n} blocks, {len(ids)} sites, {len(rows)} clauses; rational LP: {status}")
    print(f"{n} unavoidable unit-weight conflicts; weighted graph has {comps} phase component")


if __name__ == '__main__':
    random_source = Random(1534)
    small_cases(random_source)
    coupled(random_source)
    print("120 further signed rational-weight instances checked on every word")
