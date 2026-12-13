"""Sparse field calculation on the numbering, then lift joint controls."""
from itertools import product
from math import comb
from random import Random

from modular_transport_from_three_diagonal_bits import record
from numbered_color_consequences_of_cubic_tables import consequences, stride_results
from shared_integer_from_numbered_cubic_tables import totals
from shared_demand_sites_in_two_cubic_charge_graphs import Demands, FrozenForest, holds
from two_injections_for_growing_cubic_charge_demands import Injections
from two_real_capacities_on_numbered_token_rows import intersect

BINARY = tuple(product((0, 1), repeat=3))


def necessary(rows, mark):
    """Weaker subtable supplied for testing by the physical trial lemma."""
    tables = {(3,): [(mark,)]}
    for row in rows:
        s = [2*abs(i)-1 for i in row]
        miss = tuple(int(i < 0) for i in row)
        record(tables, s, (w for w in BINARY if w != miss))
    return tables


def recover(tables, length):
    log = {}
    fields = consequences(tables, log)
    found = list(stride_results(fields))
    print('number of rows and field costs', len(tables), log, 'matched supports', len(found))
    assert len(found) == 1
    ids, projections = found[0]
    assert projections == {q: p.signed(ids) for q, p in fields.items()}
    proof, survivors = intersect(tables, length, ids, fields)
    print('recovered bounds, surviving totals', proof.bounds, survivors)
    return ids, projections, proof.bounds, survivors

def relabel(p, jump=0):
    """Move the demand block past a run of whole symbols. Flip some literals."""
    names = list(range(p.n+1))
    if not jump:
        return names
    stop = p.last+1+3*jump
    names[6:p.last] = [-(j+1+3*jump) if (i**2+7*i) % 11 < 5 else j+1+3*jump
                       for i, j in enumerate(range(6, p.last))]
    names[p.last:stop] = range(6, 7+3*jump)
    assert sorted(map(abs, names)) == list(range(p.n+1))
    return names


def bench(p, mark, jump):
    rename = relabel(p, jump)
    rows = [tuple(rename[abs(i)]*(1 if i > 0 else -1) for i in c) for c in p.rows]
    rng = Random(605273+mark)
    rng.shuffle(rows)
    tab = necessary(rows, mark)
    ids, spec, bounds, survivors = recover(tab, p.L)
    # Only after the input-only call consult the producer's index list.
    assert ids == tuple(2*abs(rename[j])-1 for j in range(6, p.last))
    rev = int(rename[6] < 0)
    n = len(ids)
    for q, (sig, r) in spec.items():
        assert sig == tuple(1 if (rename[j] < 0) == rev else -1 for j in range(6, p.last))
        expected = n+mark+p.k if rev else -mark-p.k
        assert r == expected % q
    print('numbered support', ids[0], ids[-1], 'size', n, 'negative terms',
          spec[3][0].count(-1), 'residues', spec[3][1], spec[5][1])
    return rows, rename, ids, spec, bounds, survivors


def assignment(p, rows, rename, mark, x):
    frozen = FrozenForest(p)
    control = p.control(mark, x)
    if isinstance(p, Injections):
        control = p.decorate(mark, x, p.positions(x, {}))
    flows = {}
    for q in (3, 5):
        flows[q], delta = frozen.complete(p, q, control)
        assert delta == 0
    raw = p.full(control, flows)
    assert raw[2] == mark
    answer = {abs(rename[i]): z ^ int(rename[i] < 0) for i, z in raw.items()}
    assert len(answer) == p.n and all(holds(row, answer) for row in rows)
    return answer


def small(sign, n, mark):
    p = Demands(sign, spread=None if n == 13 else n)
    rows, rename, ids, spec, bounds, survivors = bench(p, mark, 0)
    assert bounds == (0, n)
    choices = [0, 0, 0]
    seen = []
    for x in product((0, 1), repeat=len(ids)):
        ok = []
        for q, (sig, r) in spec.items():
            w = sum(t == int(s == 1) for t, s in zip(x, sig, strict=True))
            ok.append(w % q == r)
        checks = [*ok, all(ok)]
        for j, bit in enumerate(checks):
            choices[j] += bit
        if all(ok):
            truth = assignment(p, rows, rename, mark, x)
            assert x == tuple(truth[(i+1)//2] for i in ids)
            seen.append(sum(x))
    assert sorted(set(seen)) == list(survivors)
    if mark != sign:
        assert choices == ([2730, 1430, 0] if n == 13 else [5461, 3004, 1])
        assert seen == ([] if n == 13 else [14])
    elif n == 13:
        assert choices == [2731, 1574, 1] and seen == [13*sign]
    else:
        assert choices == ([5461, 3004, 1] if sign == 0 else [5462, 3381, 14])
    print('free, fixed, trial, counts, lifted weights, literal clauses',
          n, sign, mark, choices, seen, len(rows))


def large(sign, mark, jump):
    p = Injections(sign)
    rows, rename, ids, spec, bounds, survivors = bench(p, mark, jump)
    n = len(ids)
    if mark == sign:
        x = [1]*(p.size+13*p.k)+[0]*(p.size+13*(1-p.k))
        z = assignment(p, rows, rename, mark, x)
        w = sum(z[(i+1)//2] == int(s == 1) for i, s in zip(ids, spec[3][0], strict=True))
        assert w in totals(n, spec) and p.size <= w <= n-p.size
    else:
        assert totals(n, spec) == [14, 29]
    a, b = bounds
    assert (a, b) == (p.size, n-p.size)
    assert bool(survivors) == (sign == mark)
    counts = []
    for primes in ((3,), (5,), (3, 5)):
        allowed = totals(n, {q: spec[q] for q in primes})
        counts.append(sum(comb(n, w) for w in allowed if a <= w <= b))
    assert min(counts[:2]) > 0
    assert bool(counts[2]) == (sign == mark)
    print('growing', sign, mark, jump, 'unrestricted totals', totals(n, spec),
          'with interval counts', counts, 'clauses', len(rows))
    return ids, spec, bounds, survivors


if __name__ == '__main__':
    for width, s, b in product((13, 14), range(2), range(2)):
        small(s, width, b)
    for s, b in product(range(2), repeat=2):
        large(s, b, 0)
        large(s, b, 147+173*s)
