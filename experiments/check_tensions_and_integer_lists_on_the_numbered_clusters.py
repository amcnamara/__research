"""Enumerate the compressed row spaces and compare the direct total test."""
from itertools import combinations, product

from cluster_counts_before_a_common_signed_row import aggregate, blocks, combine
from numbered_charge_projections_from_graph_tensions import Tension, generators
from signed_directions_in_several_numbered_field_rows import verify, propagate


def words(q, n, equations):
    # These are independent after signed compression. Track the actual
    # constant of each row as well as its coefficient vector.
    zero = (0,)*n
    out = {zero: 0}
    for p, c, row in equations:
        if p != q:
            continue
        tmp = {}
        for j in range(1, q):
            change = tuple((a*j) % q for a in row)
            for key, z in out.items():
                v = tuple((a+b) % q for a, b in zip(key, change, strict=True))
                tmp[v] = (z+c*j) % q
        assert len(tmp) == len(out)*(q-1) and out.keys().isdisjoint(tmp)
        out.update(tmp)
    return out


def verify_directions(projected, groups, partial, n, mark, sign):
    reduced = list(aggregate(projected, groups))
    m = len(groups)
    space = {q: words(q, m, reduced) for q in projected}
    successful = []
    for row, z in space[3].items():
        if not any(row):
            continue
        s = tuple(x if x < 2 else -1 for x in row)
        if not partial and 0 in s:
            continue
        f = tuple(x % 5 for x in s)
        if f not in space[5]:
            continue
        ids, coeffs = [], []
        off = 0
        for block, a in zip(groups, s, strict=True):
            if a:
                off += len(block)*int(a == -1)
                for i, b in block:
                    ids.append(i)
                    coeffs.append((2*b-1)*a)
        # Execute ordinary membership on the original numbered supports.
        got = verify(projected, ids, tuple(coeffs))
        assert got[3][1] == (off-z) % 3
        assert got[5][1] == (off-space[5][f]) % 5
        minimum = 60*sum(a != 0 for a in s)
        assert len(ids) == 2*minimum+13
        feasible = [w for w in range(minimum, len(ids)-minimum+1)
                    if all(w % q == got[q][1] for q in got)]
        assert len(feasible) == int(mark == sign)
        successful.append((s, feasible))
    assert len(successful) == (0 if n == 4 else 4 if partial else 2)
    return len(successful)


def reader(p, mark, fields, log):
    # The real proof gives these bounds on a valid token block.
    # Check the designation and sign class on every returned block.
    promised = {frozenset(2*abs(p.mask[i])-1 for i in group): group for group in p.pools}
    groups = blocks(fields, p.ids)
    by = {2*abs(v)-1: int(v > 0) for v in p.mask}
    assert {frozenset(i for i, b in h) for h in groups} == set(promised)

    def verified(group):
        assert len({by[i] ^ b for i, b in group}) == 1
        return range(60, len(group)-60+1)

    live = combine(fields, p.ids, verified, log)
    assert log['cost'] == 14 and live == (mark == p.sign)
    # Even the scalar orientation rule from the crossed case cannot
    # connect all these classes: the graph columns are distinct.
    stats = {}
    assert propagate(fields, p.ids, stats) is None
    assert stats['reason'] == 'disconnected'
    return groups


def literal(n, partial, sign):
    edges = tuple(combinations(range(n), 2))
    p = Tension(edges, partial, sign, 202618+n+sign)
    m = len(edges)
    photo = p.score(sign, p.honest())
    print('actual word', n, partial, sign, photo, flush=True)
    for mark in (sign, 1-sign):
        log = {}
        fields = p.numbered(mark, log)
        ranks = tuple(map(len, fields.values()))
        assert ranks == ((n+m, 1+m) if partial else (n-1, m))
        groups = reader(p, mark, fields, log)
        size = verify_directions(fields, groups, partial, n, mark, sign)
        print('trial, ranks, directions, sizes, lists, survivor, modular rows', mark,
              ranks, size, log['sizes'], log['cost'], log.get('survivor'),
              log['modular clauses'], flush=True)


def finite_controls():
    # Enumerate all nonempty labelled graphs through five vertices,
    # independently computing the solutions by colour and by row span.
    count = 0
    for n in range(2, 6):
        possible = list(combinations(range(n), 2))
        for mask in range(1, 1 << len(possible)):
            edges = [e for a, e in enumerate(possible) if mask >> a & 1]
            potentials = {tuple((v[i]-v[j]) % 3 for i, j in edges)
                          for v in product(range(3), repeat=n)}
            proper = sum(0 not in s for s in potentials)
            public = list(generators(edges, True))
            gradient = []
            for q, row in public:
                if q == 3 and set(row).issubset(range(1, len(edges)+1)):
                    gradient.append(row)
            joint = {tuple((sum(c*r.get(i+1, 0) for c, r in zip(coeff, gradient))) % 3
                           for i in range(len(edges)))
                     for coeff in product(range(3), repeat=len(gradient))}
            assert joint == potentials
            directions = 0
            for t, row in product((-1, 0, 1), joint):
                z = tuple(-1 if a == 2 else a for a in row)
                if any(z) or t:
                    directions += all(3*(t+v) % 5 in (0, 1, 4) for v in z)
            assert directions == 2*proper
            count += 1
    print('all labelled graphs with an edge', count)


if __name__ == '__main__':
    for size, partial, sign in product((3, 4), (False, True), (0, 1)):
        literal(size, partial, sign)
    finite_controls()
