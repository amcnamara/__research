"""Exact projected-label barriers and nonlinear refreshes on majority shares."""

from itertools import combinations, product

from witness_pencils import rank
from witness_preserving_pins import majority_clauses, raw, star


def bit(w, i):
    return (w >> i) & 1


def project(w, sites):
    return sum(bit(w, i) << j for j, i in enumerate(sites))


def affine_image(values):
    values = list(values)
    image = {values[0]}
    for v in values[1:]:
        delta = v ^ values[0]
        image |= {x ^ delta for x in image}
    return image


def signatures(words, sites):
    return [sum(bit(w, i) << j for j, w in enumerate(words)) for i in sites]


def gates(n, edges):
    """The return table gives the raw signed AND graph on every output scope."""
    factors = []
    for i, j in edges:
        for flip in (0, 2, 1):
            output = n + len(factors)
            scope = i, j, output
            allowed = {p | (int((p ^ flip) == 3) << 2) for p in range(4)}
            rows = [tuple(-(v+1) if bit(bad, k) else v+1 for k, v in enumerate(scope))
                    for bad in range(8) if bad not in allowed]
            assert len(rows) == 4 and all(len(set(map(abs, row))) == 3 for row in rows)
            factors.append((i, j, output, flip, allowed, rows))
    return factors


def extend(a, factors):
    w = a
    for i, j, out, flip, _, _ in factors:
        p = bit(a, i) + 2*bit(a, j)
        w |= int((p ^ flip) == 3) << out
    return w


def spectrum_and_barrier(n, edges):
    factors = gates(n, edges)
    words = [extend(a, factors) for a in range(1 << n)]
    cols = signatures(words, range(n + len(factors)))
    mask = (1 << len(words))-1
    assert len({min(s, mask ^ s) for s in cols}) == len(cols)
    # All y_ij are distinct quadratic monomials and z_ij=y_ij XOR a_i.
    assert rank([w ^ words[0] for w in words]) == n+len(edges)
    cases = 0
    for i, j, out, flip, allowed, rows in factors:
        triples = {project(w, (i, j, out)) for w in words}
        assert triples == allowed and affine_image(triples) == set(range(8))
        for x in range(4):
            sign = -1 if (x ^ flip) == 3 else 1
            si, sj = (-1)**bit(x ^ flip, 0), (-1)**bit(x ^ flip, 1)
            assert 2*sign == 1+si+sj-si*sj
            cases += 1
        # Every one of the four rows is live on the maximal affine projection,
        # although all four pass on every genuinely extended source word.
        lifted = [sum(bit(p, k) << v for k, v in enumerate((i, j, out))) for p in range(8)]
        assert [raw(w, rows) for w in lifted] == [int(p not in allowed) for p in range(8)]
        assert all(sum(raw(w, [row]) for w in lifted) == 1 for row in rows)
    degrees = [sum(i in e for e in edges) for i in range(n)]
    assert len(set(degrees)) == 1
    D = degrees[0]
    count = 0
    minimum = len(factors)
    for a, b in combinations(range(1 << n), 2):
        changed = words[a] ^ words[b]
        cost = (changed >> n).bit_count()
        minimum = min(minimum, cost)
        for i in range(n):
            if bit(a ^ b, i):
                incident = [n+3*j+(0 if bit(changed, n+3*j) else (1 if i == x else 2))
                            for j, (x, y) in enumerate(edges) if i in (x, y)]
                assert len(set(incident)) == D and all(bit(changed, v) for v in incident)
        assert cost >= D and changed.bit_count() >= D+1
        count += 1
    assert minimum == D
    return cases, count, minimum


def majority_charts():
    n = 4
    edges = list(combinations(range(n), 2))
    factors = gates(n, edges)
    nlive = n+len(factors)
    votes = 5
    words = []
    for choices in product(range(4), repeat=n):
        triples = [star(c, bit(votes, i)) for i, c in enumerate(choices)]
        a = sum(bit(p, 0) << i for i, p in enumerate(triples))
        others = sum((p >> 1) << (2*i) for i, p in enumerate(triples))
        # Include an opposite copy of y_01 and a genuinely distinct affine probe.
        base = extend(a, factors) | (others << nlive)
        aliases = (1 ^ bit(base, n)) | ((bit(base, 0)^bit(base, n+3)) << 1)
        words.append(base | aliases << (nlive+2*n))
    hist = []
    for step in range(n+1):
        present = {w % (1 << n) for w in words}
        assert present == set(range(1 << n))
        cols = signatures(words, range(nlive+2*n+2))
        full = (1 << len(words))-1
        assert cols[n] == (full ^ cols[-2]) and cols[-1] == (cols[0]^cols[n+3])
        # The tightest affine chart is the affine hull of *these* actual words.
        # Its signed-equivalence classes and projected ranks are read exactly
        # by restricting the coordinate functions to this full list.
        classes = [min(s, full ^ s) for s in cols]
        assert len(set(classes[:nlive])) == nlive and 0 not in classes[:nlive]
        local = 0
        for i, j, out, _, allowed, _ in factors:
            triples = {project(w, (i, j, out)) for w in words}
            assert triples == allowed and len(affine_image(triples)) == 8
            local += 4
        representatives = [classes.index(key) for key in set(classes[:nlive])]
        projected = {a: project(next(w for w in words if w % 16 == a), representatives)
                     for a in present}
        assert all((projected[a]^projected[b]).bit_count() > 2
                   for a, b in combinations(present, 2))
        hist.append((len(words), rank([w ^ words[0] for w in words]), local))
        if step < n:
            # With this vote fixed, forcing the two nondistinguished shares to
            # the vote always satisfies that majority, changing <=2 live labels.
            target = 3*bit(votes, step)
            for w in words:
                normalized = (w & ~(3 << (nlive+2*step))) | (target << (nlive+2*step))
                assert normalized in words
            words = [w for w in words if ((w >> (nlive+2*step)) & 3) == target]
    assert len(words) == 16
    return hist


def refresh_control():
    n = 3
    factors = gates(n, list(combinations(range(n), 2)))
    read_rows = [row for *_, rows in factors for row in rows]
    outputs = [3*n+i+1 for i in range(n)]
    majorities = [row for i in range(n)
                  for row in majority_clauses(tuple(3*i+j+1 for j in range(3)), outputs[i])]
    old = [tuple(outputs)]
    # Compare every setting of the private readouts, including arbitrary
    # initially false gate values. Each wrong gate produces one failed raw row.
    read_costs = []
    for a in range(1 << n):
        correct = extend(a, factors) >> n
        costs = [raw(a | r << n, read_rows) for r in range(1 << len(factors))]
        assert costs == [(correct ^ r).bit_count() for r in range(1 << len(factors))]
        read_costs.append(costs)
    tested = refreshed_true = 0
    for shares in range(1 << (3*n)):
        a = sum(bit(shares, 3*i) << i for i in range(n))
        votes = sum(int(((shares >> (3*i)) & 7).bit_count() >= 2) << i for i in range(n))
        unanimous = sum(7*bit(votes, i) << (3*i) for i in range(n))
        norm = unanimous | (votes << (3*n))
        normalized_loss = raw(norm, majorities+old)
        actual_readouts = extend(votes, factors)
        assert raw(actual_readouts, read_rows) == 0
        if a != votes and votes:
            assert ((extend(a, factors)^actual_readouts) >> n).bit_count() >= 2
            refreshed_true += 1
        for o in range(1 << n):
            before = raw(shares | (o << (3*n)), majorities+old)
            assert normalized_loss <= before
            assert all(normalized_loss <= before+extra for extra in read_costs[a])
            tested += len(read_costs[a])
    return tested, refreshed_true


def split_clause_control(D=3):
    # Fix one old literal's forbidden sign. The other two literals use their
    # truth bits; they are genuine inputs to every per-neighbor readout clause.
    local_checks = global_checks = tied_minima = 0
    for forbidden in range(2):
        rows = []
        left, b, c = 0, 1+D, 2+D
        for j in range(D):
            for beta in range(2):
                out = 3+D+2*j+beta
                scope = left, 1+j, out
                for a, neighbor in product(range(2), repeat=2):
                    wrong = 1 ^ int(a == forbidden and neighbor == beta)
                    rows.append(tuple(-(i+1) if b0 else i+1
                                      for i, b0 in zip(scope, (a, neighbor, wrong))))
                rows.append((-(out+1), b+1, c+1))
        assert all(len(row) == len(set(map(abs, row))) == 3 for row in rows)
        for a, neighbor, bv, cv in product(range(2), repeat=4):
            boundary = a | (neighbor << 1) | (bv << b) | (cv << c)
            truth = int(a == forbidden) << neighbor
            loss = int(a == forbidden and not (bv or cv))
            totals = [raw(boundary | (p << (3+D)), rows[:10]) for p in range(4)]
            assert min(totals) == totals[truth] == loss
            assert totals.count(loss) == 1+loss
            tied_minima += int(totals.count(loss) == 2)
            local_checks += 4
        gates_truth = []
        for boundary in range(1 << (3+D)):
            a = bit(boundary, 0)
            vals = sum(int(a == forbidden and bit(boundary, 1+j) == beta) << (2*j+beta)
                       for j in range(D) for beta in range(2))
            gates_truth.append(vals)
            loss = int(a == forbidden and not (bit(boundary, b) or bit(boundary, c)))
            totals = [raw(boundary | (p << (3+D)), rows) for p in range(1 << (2*D))]
            assert min(totals) == totals[vals] == D*loss
            global_checks += len(totals)
        sig = signatures(gates_truth, range(2*D))
        full = (1 << len(gates_truth))-1
        assert len({min(s, s ^ full) for s in sig}) == 2*D
        for x, y in combinations(range(len(gates_truth)), 2):
            if bit(x, 0) != bit(y, 0):
                assert (gates_truth[x]^gates_truth[y]).bit_count() >= D
    return local_checks, global_checks, tied_minima


def reused_output_control():
    edges = list(combinations(range(4), 2))
    gate = []
    for u, v in product(range(2), repeat=2):
        forbidden = (u, v, 1 - u*v)
        gate.append(tuple(-site if value else site for site, value in enumerate(forbidden, 5)))
    checks = 0
    for selector in range(1 << len(edges)):
        graph = [e for j, e in enumerate(edges) if bit(selector, j)]
        readers = [row for i, j in graph for row in ((-7, -(i+1), j+1), (-7, i+1, -(j+1)))]
        maximum_cut = max(sum(bit(x, i) != bit(x, j) for i, j in graph) for x in range(16))
        changes = []
        for boundary in range(1 << 6):
            honest = boundary | ((bit(boundary, 4) * bit(boundary, 5)) << 6)
            wrong = honest ^ (1 << 6)
            assert raw(honest, gate) == 0 and raw(wrong, gate) == 1
            changes.append(raw(honest, readers) - raw(wrong, readers))
        for budget in range(1, 7):
            assert max(changes) - budget == maximum_cut - budget
            assert all(value <= budget for value in changes) == (maximum_cut <= budget)
            checks += 1
    return checks


if __name__ == "__main__":
    for n, es in ((4, list(combinations(range(4), 2))),
                  (6, [(x, y) for x in range(3) for y in range(3, 6)])):
        print("vertices, sign identities, true-word pairs, minimum readout changes:",
              n, spectrum_and_barrier(n, es))
    print("successive charts (true words, affine rank, live gate rows):", majority_charts())
    print("all raw refresh comparisons; true changes requiring nonlinear refresh:", refresh_control())
    print("minterm split local/three-neighbor costs, tied single-neighbor optima:", split_clause_control())
    print("Shared-output cost budgets against exact graph cuts:", reused_output_control())
