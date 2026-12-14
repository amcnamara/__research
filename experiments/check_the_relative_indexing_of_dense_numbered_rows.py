"""Controls on the affine projections. See the separate literal stream test."""
from random import Random

from dense_checks_on_numbered_demand_intervals import Dense, checks, columns, projective
from joint_cover_on_reindexed_demand_checks import assignment, centered, solve
from relative_indexing_of_numbered_common_zero_kernels import align


def trial(move, sign):
    c = columns()
    c[5][0], c[5][move] = c[5][move], c[5][0]
    p = Dense({q: checks(q, v) for q, v in c.items()}, sign)
    for mark in (0, 1):
        fields = p.numbered(mark, {})
        chart = align(fields)
        assert chart.certified_partition and len(chart.groups) == 110
        assert chart.centered == (sign != mark)
        if chart.centered:
            assert centered(chart.groups, fields) == chart.checks
            r = solve(chart.checks, len(chart.groups))
            assert r.dimensions == (5, 4) and r.uncovered == int(move == 2)
            print("projected", move, sign, mark, chart.groups[0][:3], r.uncovered)
            if r.excess:
                x = assignment(chart.groups, r.excess)
                for q, rows in fields.items():
                    for row in rows:
                        assert sum(a*(x[t[0]] if t else 1) for t,a in row.items()) % q == 0


def repeated(size):
    """Two simplex row spaces replicated to a common length, plus one zero."""
    words = {q: projective(q, size) for q in (3, 5)}
    # It suffices to include one full copy for each prime. Pad with the
    # first column. Duplicate one joint column and append a free pool.
    n = len(words[5]) + 2
    rng = Random(size+842)
    labels = rng.sample(range(5, 1000*n), 133*n)
    groups = tuple(tuple((x, rng.randrange(2)) for x in labels[i:i+133])
                   for i in range(0,len(labels),133))
    fields = {}
    for q in (3, 5):
        cols = words[q] + [words[q][0]] * (n-1-len(words[q])) + [(0,)*size]
        rows = []
        for coeff in zip(*cols, strict=True):
            row = {(): 0}
            for g, a in zip(groups, coeff, strict=True):
                if a:
                    row[()] += a*(sum(1-b for _, b in g)-59)
                    row.update({(x,):a*(2*b-1) for x,b in g})
            rows.append(row)
        rng.shuffle(rows)
        fields[q] = rows
    by_column = align(fields, labels)
    named = align(fields, labels, groups)
    assert by_column.centered and named.centered
    assert not by_column.certified_partition and named.certified_partition
    assert len(by_column.groups) == len(named.groups) == n
    assert len(align(fields).groups) == n-1

    def names(chart):
        out = []
        for col in zip(*chart.checks[3], *chart.checks[5], strict=True):
            opp = tuple(-x%3 for x in col[:size]) + tuple(-x%5 for x in col[size:])
            out.append(min(col,opp))
        return sorted(out)

    assert names(by_column) == names(named)
    assert {frozenset(x for x,_ in g) for g in by_column.groups} != {
        frozenset(x for x,_ in g) for g in groups}
    print("two simplex checks", size, n, "distance at least", 3**(size-1), 5**(size-1))


if __name__ == "__main__":
    for k in range(2, 6):
        repeated(k)
    for j in (1, 2):
        for s in range(2):
            trial(j, s)
