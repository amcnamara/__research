"""Exact two-qubit controls for extracting a classical word through binary clauses."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import gcd

FRAMES = (
    ((0, 1, 1, 1), (-3, -1, 2, -1), (-1, -1, -1, 2), (-3, 4, -3, -1)),
    ((0, 2, -1, -1), (1, 1, 1, 1), (-3, 1, 4, -2), (-3, 1, -1, 3)),
    ((0, -1, -1, -1), (2, 1, 0, -1), (1, -3, 4, -1), (4, -3, -2, 5)),
    ((0, 0, 0, 1), (1, 0, 1, 0), (1, 2, -1, 0), (-1, 1, 1, 0)),
)
# Each column of SIGNS gives the eigenvalues of one observable in its frame.
SIGNS = ((1, 1, -1), (1, -1, 1), (-1, 1, 1), (-1, -1, 1))


def dot(u, v):
    return sum(a*b for a, b in zip(u, v))


def rank(vectors):
    orthogonal = []
    for vector in vectors:
        for w in orthogonal:
            size, proj = dot(w, w), dot(vector, w)
            vector = tuple(size*x-proj*y for x, y in zip(vector, w))
            divisor = gcd(*vector)
            if divisor:
                vector = tuple(x//divisor for x in vector)
        if any(vector):
            orthogonal.append(vector)
    return len(orthogonal)


def kernel_basis(rows):
    a = [[Q(x) for x in row] for row in rows]
    pivots = []
    for j in range(4):
        p = len(pivots)
        index = next((k for k in range(p, len(a)) if a[k][j]), None)
        if index is None:
            continue
        a[p], a[index] = a[index], a[p]
        scale = a[p][j]
        a[p] = [x/scale for x in a[p]]
        for k, row in enumerate(a):
            if k != p:
                mult = row[j]
                a[k] = [x-mult*y for x, y in zip(row, a[p])]
        pivots.append(j)
    result = []
    for j in range(4):
        if j not in pivots:
            v = [Q(0)]*4
            v[j] = 1
            for k, p in enumerate(pivots):
                v[p] = -a[k][j]
            result.append(tuple(v))
    return result


def pair_events(frame):
    return {(s, i, j):tuple(w for w, pattern in zip(frame, SIGNS)
                             if pattern[i] == pattern[j] == s)
            for s in (-1, 1) for i, j in combinations(range(3), 2)}


def sign_choices(psi, event):
    return [(s, i, j) for (s, i, j), bad in event.items()
            if all(dot(psi, row) == 0 for row in bad)]


def coverage(psi, events):
    return sum(len({s for s, _, _ in sign_choices(psi, e)}) == 2 for e in events)


def observable_vector(frame, index, psi):
    weights = [Q(dot(w, psi)*sign[index], dot(w, w)) for w, sign in zip(frame, SIGNS)]
    return tuple(sum(a*w[j] for a, w in zip(weights, frame)) for j in range(4))


def controls():
    pairs = tuple(combinations(range(3), 2))
    assert all(dot(x, y) == 0 for f in FRAMES for x, y in combinations(f, 2))
    assert all(any(x) for f in FRAMES for x in f)
    gram = [[Q(sum(row[i]*row[j] for row in SIGNS), 4) for j in range(3)] for i in range(3)]
    assert gram[0][1] == 0 and gram[0][2] == gram[1][2] == -Q(1, 2)
    assert 1 + 2*gram[0][1]*gram[0][2]*gram[1][2] - sum(gram[i][j]**2 for i,j in pairs) == Q(1,2)
    events = [pair_events(f) for f in FRAMES]
    kernels = sorted({rows for e in events for rows in e.values() if rows})
    # Enumerate all intersections of up to d-1 defining kernels.
    best = 0
    for size in range(4):
        for chosen in combinations(kernels, size):
            for psi in kernel_basis([v for rows in chosen for v in rows]):
                best = max(best, coverage(psi, events))
    assert best == 4

    # A single pair that excludes both corners would need the ray to kill
    # every state where those two coordinates agree, for each of four tests.
    for choices in product(pairs, repeat=4):
        rows = [row for f, (i, j) in zip(FRAMES, choices)
                for row, signs in zip(f, SIGNS) if signs[i] == signs[j]]
        assert rank(rows) == 4
    anchor = (1, 0, 0, 0)
    assert coverage(anchor, events) == 4
    # The trace supplies three positive eigenline weights besides the rare line.
    assert all(f[0][0] == 0 and all(w[0] for w in f[1:]) for f in FRAMES)
    # Shared type signs, with even and odd ports reused by overlapping tests.
    n = 5
    fixed = {}
    clauses = []
    binary = []
    for t, (frame, event) in enumerate(zip(FRAMES, events)):
        selected = [next(p for p in sign_choices(anchor, event) if p[0] == s) for s in (-1,1)]
        local = [observable_vector(frame, i, anchor) for i in range(3)]
        gauge = lambda j: 1 if j % 3 != 1 else -1
        for start in range(n):
            for step in (0, 1):
                j = (start+step)%n
                # The first and third frames share their odd matrix at each site.
                keys = [(t, 0, start), (t, 1, j), (0 if t == 2 else t, 2, start)]
                literals = []
                for k, key in enumerate(keys):
                    orientation = gauge(sum(key))
                    vec = local[k]
                    # A fixed tie breaker models a tiny common perturbation.
                    a = dot(anchor, vec)
                    tie = dot((1, 2, 4, 8), vec)
                    assert a or tie
                    value = orientation * (1 if (a or tie) > 0 else -1)
                    assert fixed.setdefault(key, value) == value
                    literals.append((key, orientation))
                clauses.append(literals)
                for s, x, y in selected:
                    binary.append((literals[x], literals[y], s))
    def value(lit):
        return fixed[lit[0]]*lit[1]
    assert all(not (value(x) == value(y) == s) for x, y, s in binary)
    assert all(len({value(lit) for lit in c}) == 2 for c in clauses)
    return len(kernels), len(clauses), len(binary)


def guarded_controls():
    import contextual_plane_relaxation as guarded

    contexts = guarded.square_contexts()
    counters = []
    corners = 0
    for _, parity, _, projectors in contexts:
        allowed = [word for word, p in zip(guarded.BITS3, projectors) if guarded.trace(p)]
        costs = Counter()
        for forbidden in guarded.BITS3:
            if sum(forbidden)%2 == parity:
                continue
            rows = [guarded.compiled_rows((0, 0, 0, *(a^b for a, b in zip(w, forbidden))))
                    for w in allowed]
            for index, tested in enumerate(zip(*rows)):
                for bit in (0, 1):
                    corners += 1
                    options = [tuple(k for k, w in enumerate(tested) if w[i] == w[j] == bit)
                               for i, j in combinations(range(3), 2)]
                    if all(options):
                        assert index == 6 and bit == 0 and all(len(v) == 1 for v in options)
                        costs[tuple(sorted(v[0] for v in options))] += 1
        assert costs == Counter(combinations(range(4), 3))
        counters.append(costs)

    true_corners = 0
    for old in guarded.BITS3:
        if not any(old):
            continue
        for _, parity, _, projectors in contexts:
            allowed = [w for w, proj in zip(guarded.BITS3, projectors) if guarded.trace(proj)]
            for forbidden in guarded.BITS3:
                if sum(forbidden)%2 == parity:
                    continue
                rows = [guarded.compiled_rows((*old, *(x^y for x,y in zip(w, forbidden))))
                        for w in allowed]
                for tested in zip(*rows):
                    for bit in (0, 1):
                        assert any(all(p[i] != bit or p[j] != bit for p in tested)
                                   for i,j in combinations(range(3), 2))
                        true_corners += 1
    assert true_corners == 7*384

    pooled_corners = 0
    for _, parity, _, projectors in contexts:
        allowed = [w for w, proj in zip(guarded.BITS3, projectors) if guarded.trace(proj)]
        for forbidden in guarded.BITS3:
            if sum(forbidden)%2 == parity:
                continue
            trials = [(old, guarded.compiled_rows((*old, *(x^y for x,y in zip(w, forbidden)))))
                      for old in guarded.BITS3 for w in allowed]
            for k, bit in product(range(8), range(2)):
                def absent_on(samples):
                    return any(all(t[k][i] != bit or t[k][j] != bit for _, t in samples)
                               for i,j in combinations(range(3), 2))
                assert absent_on([(old,t) for old,t in trials if any(old[:2])])
                if not absent_on(trials):
                    assert k in (0,2,4,6) and bit == 0
                    pooled_corners += 1
    assert pooled_corners == 96

    for mask in range(256):
        support = {w for i,w in enumerate(guarded.BITS3) if mask & (1 << i)}
        def majority(words):
            return tuple(int(sum(bits) >= 2) for bits in zip(*words))
        if ((0,0,0) not in support
                and all(majority(ws) in support for ws in combinations(support,3))):
            assert any(all(w[i] or w[j] for w in support) for i,j in combinations(range(3),2))

    matchings = Counter()
    for rows in product(*(scope for scope, _, _, _ in contexts)):
        edges = [set((i,j)) for i,j in combinations(range(6), 2)
                 if rows[i]//3 != rows[j]//3 and rows[i]%3 != rows[j]%3]
        matching = max(k for k in range(4)
                       if any(len(set().union(*es)) == 2*k for es in combinations(edges,k)))
        matchings[matching] += 1
    assert matchings == {2:153, 3:576}
    for i, j in combinations(range(9), 2):
        matrices = [contexts[k//3][2][k%3] for k in (i, j)]
        a, b = matrices
        sign = 1 if i//3 == j//3 or i%3 == j%3 else -1
        assert guarded.mul(a,b) == guarded.scale(sign,guarded.mul(b,a))

    tested = 0
    for psi in product((-1, 0, 1), repeat=4):
        length = dot(psi, psi)
        if not length:
            continue
        error_sum = 0
        for (_, _, _, family), cost in zip(contexts, counters):
            ps = [Q(sum(p[4*i+j]*psi[i]*psi[j] for i,j in product(range(4),repeat=2)),
                    8*length) for p in family if guarded.trace(p)]
            contributions = sum(min(ps[k] for k in triple) for triple in cost)
            ordered = sorted(ps)
            assert contributions == 3*ordered[0]+ordered[1]
            error_sum += contributions
        assert error_sum >= 2 or (2-error_sum)**2 <= 2
        tested += 1
    return corners, sum(matchings.values()), tested


def local_source_controls():
    """Conditionally correlated old/square registers in all six old port orders."""
    import contextual_plane_relaxation as guarded
    contexts = guarded.square_contexts()
    words = guarded.BITS3
    table = []
    for _, parity, _, projectors in contexts:
        live = [(w, mat) for w,mat in zip(words,projectors) if guarded.trace(mat)]
        for forbidden in words:
            if sum(forbidden)%2 == parity:
                continue
            for k in (0,2,4,6):
                columns = []
                for w, mat in live:
                    guards = tuple(x^y for x,y in zip(w,forbidden))
                    columns.append((mat, [guarded.compiled_rows((*old,*guards))[k] for old in words]))
                table.append(columns)
    tested = 0
    for weights in [(0,1,2,3,4,5,6,7), (4,1,0,2,5,3,7,6), (1,0,0,0,0,0,0,0),
                    (0,3,3,0,3,0,0,0), (0,0,0,1,0,0,0,0)]:
        total = sum(weights)
        p = Q(weights[0], total)
        costs = {(i,j):Q(sum(z for w,z in zip(words,weights) if w[i] == w[j] == 0), total)
                 for i,j in combinations(range(3), 2)}
        mu = min(costs.values())
        results = []
        for order in permutations(range(3)):
            indices = [words.index(tuple(w[i] for i in order)) for w in words]
            value = 0
            for columns in table:
                errors = [0,0,0]
                for mat, patterns in columns:
                    for site,(weight,idx) in enumerate(zip(weights,indices)):
                        if not weight:
                            continue
                        psi = (1,(-1)**(site%2),(-1)**((site//2)%2),(-1)**(site//4))
                        mass = weight*sum(mat[4*i+j]*psi[i]*psi[j] for i,j in product(range(4),repeat=2))
                        for pair,(a,b) in enumerate(combinations(range(3),2)):
                            if patterns[idx][a] == patterns[idx][b] == 0:
                                errors[pair] += mass
                value += min(errors)
            value = Q(value,32*total)
            remainder = 2*p-(value-24*(mu-p))
            assert remainder <= 0 or remainder**2 <= 2*p*p
            if costs[tuple(sorted(order[:2]))] == mu:
                assert value <= 24*mu+72*p
            results.append(value)
            tested += 1
        if p == 0:
            assert min(results) == 24*mu
    return tested


def comparison_controls():
    identities = 0
    for flips in product((-1, 1), repeat=3):
        for row in SIGNS:
            b = [x*s for x,s in zip(row, flips)]
            for i,j,k in permutations(range(3)):
                def delta(sign):
                    return int(b[i] == b[j] == sign) - int(b[i] == b[k] == sign)
                assert 2*(delta(1)-delta(-1)) == b[j]-b[k]
                identities += 1
    n = 9
    # A literal is a (zero-based index, positive polarity flag).
    z = lambda j: n+j%(n-1)
    clauses = [((i,False),(i+1,True),(z(i),True)) for i in range(n-1)]
    clauses += [((z(i),False),(z(i+1),True),(z(i+2),True)) for i in range(n-1)]
    clauses += [((0,True),(z(0),True),(z(1),True)),((n-1,False),(z(n-2),True),(z(n-3),True))]
    assert all({s for c in clauses for j,s in c if j==i} == {True,False} for i in range(2*n-1))
    worlds = [[int(i>=t) for i in range(n)]+[1]*(n-1) for t in range(n+1)]
    assert rank([tuple(1-2*w[i] for w in worlds) for i in range(n)]) == n
    worlds += [[int(i%2==1) for i in range(n)] + [int(i%2==1) for i in range(n-1)],
               [1]*n+[0]*(n-1), [0]*(2*n-1)]
    differences = []
    outcomes = set()
    for number, clause in enumerate(clauses):
        ports = [[w[i] if s else 1-w[i] for i,s in clause] for w in worlds]
        pair_vectors = [tuple(int(p[i] == p[j] == 0) for p in ports)
                        for i,j in combinations(range(3),2)]
        assert all(not any(p[:n+1]) for p in pair_vectors)
        for p,q in combinations(pair_vectors,2):
            differences.append(tuple(x-y for x,y in zip(p,q)))
        if number == 1:
            for seed in permutations((1,2,3)):
                score = [dot(p[-3:],seed) for p in pair_vectors]
                assert score.count(min(score)) == 1
                outcomes.add(score.index(min(score)))
    assert rank(differences) == 3 and len(outcomes) == 3
    return identities, n, rank(differences)


def biased_grid_control():
    from signed_source_proposal import quantiles, projected_pair_grid
    rows = ((1,0,0), (0,1,0), (1,1,1), (0,1,-1), (-1,0,0))
    offsets = list(map(Q, (0,1,-1,0,0)))
    bad = [(0,1,1,-1), (1,2,-1,1), (2,3,1,-1), (3,4,-1,-1), (0,4,1,1)]
    size = 11
    def table(cut):
        return [projected_pair_grid(rows[i][cut:],rows[j][cut:],size)
                for i,j,_,_ in bad]
    def loss(means, grids):
        return sum(Q(sum((means[i]+x >= 0)==(a==1) and (means[j]+y >= 0)==(b==1)
                         for x,y in grid),len(grid))
                   for (i,j,a,b),grid in zip(bad,grids))
    initial = loss(offsets,table(0))
    for k in range(3):
        choices = [[old+x*row[k] for old,row in zip(offsets,rows)] for x in quantiles(1,size)]
        grids = table(k+1)
        offsets = min(choices,key=lambda c: loss(c,grids))
    final = loss(offsets,table(3))
    assert final <= initial and final.denominator == 1
    return str(initial),int(final)


if __name__ == '__main__':
    k, n, b = controls()
    print(f'{k} distinct nonempty pair kernels, 81 antipodal choices excluded, '
          f'{n} native triples and {b} binary clauses satisfied')
    corners, choices, states = guarded_controls()
    print(f'{corners} false and {7*corners} true block corners, {choices} square selections, {states} exact state costs')
    print('Checked all 256 ternary relations and the 96 possible pooled corner costs')
    print('Original clause distributions and port-order comparisons:', local_source_controls())
    print('Signed difference identities and connected OR observable/comparison ranks:', comparison_controls())
    print('Biased two-score grid, initial estimate and final failed clauses:', biased_grid_control())
