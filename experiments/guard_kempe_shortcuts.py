"""Trace both selected opposite pairs in actual private NAE color triangles."""

from collections import defaultdict
from itertools import combinations, permutations, product


def triangle_choices(literals):
    choices = []
    for filling in permutations(range(3)):
        if any(x == y for x, y in zip(literals, filling)):
            continue
        # A literal belongs to the truth-color subgraph attachment
        # when its private neighbor is one of the two truth colors.
        ports = tuple(i for i,x in enumerate(filling) if x != 2)
        assert len(ports) == 2 and literals[ports[0]] != literals[ports[1]]
        choices.append((ports, filling))
    return choices


def clauses_for_l1(a,b,c,split,j,k):
    return [(1,a,j), (1-j,split,0), (1-split,b,k), (1-k,c,0)]


def local_audit():
    counts = defaultdict(int)
    for a,b,c,s,j,k in product(range(2),repeat=6):
        tests = clauses_for_l1(a,b,c,s,j,k)
        if not all(len(set(row)) == 2 for row in tests):
            continue
        if not a:
            continue
        assert j == 0
        cx, cy, cz, cw = map(triangle_choices, tests)
        assert all(len(l) == 2 for l in (cx,cy,cz,cw))
        successes = 0
        for (p,_),(q,_),_,_ in product(cx,cy,cz,cw):
            successes += p == (0,2) and q == (0,2)
        assert successes == 4
        counts[(b,c)] += 1
    return sum(counts.values()), len(counts)


def order_clauses(rows):
    loc = defaultdict(lambda:[[],[]])
    for i, row in enumerate(rows):
        assert len({abs(x) for x in row}) == 3
        for x in row:
            loc[abs(x)][int(x>0)].append(i)
    mixed = {v for v,(a,b) in loc.items() if a and b}
    pairs = {v: (loc[v][0][0], loc[v][1][0]) for v in mixed}
    used = set()
    selected = {}
    for v, pair in sorted(pairs.items()):
        if not used.intersection(pair):
            selected[v] = pair
            used.update(pair)
    assert 5 * len(selected) >= len(mixed)
    reordered = list(rows)
    for v, pair in selected.items():
        for i in pair:
            reordered[i] = sorted(rows[i], key=lambda x: abs(x) != v)
    return reordered, len(selected)


def order_audit():
    totals = [0,0]
    for n in range(3,9):
        for seed in range(24):
            rows = []
            triples = list(combinations(range(1,n+1),3))
            for i in range(2*n+1):
                raw = triples[(i*i+(seed+1)*i+seed)%len(triples)]
                rows.append([x if (seed+3*i+j*j)%5 < 2 else -x for j,x in enumerate(raw)])
            ordered, lower = order_clauses(rows)
            for bits in product(range(2),repeat=n):
                n_true = sum(bits[abs(row[0])-1] == (row[0] > 0) for row in ordered)
                assert n_true >= lower
                totals[1] += 1
            totals[0] += 1
    return tuple(totals)


def independent_switches():
    # A fixed seed with three eligible clauses. An observed through-path
    # needs one edit in a separate pair of private triangles.
    families = [triangle_choices((1,1,0)), triangle_choices((1,0,0))]*3
    bins = [0]*4
    for initial in product(*families):
        count = sum(initial[i][0]==(0,2) and initial[i+1][0]==(0,2)
                    for i in range(0,6,2))
        bins[count] += 1
    assert bins == [27,27,9,1]
    return bins


if __name__ == '__main__':
    print('Eligible local Boolean fillings and old suffixes:', local_audit())
    print('Clause orders and all old-word tests:', order_audit())
    print('Independent path counts on the three-clause patch:', independent_switches())
