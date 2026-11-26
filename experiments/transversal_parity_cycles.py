"""Finite checker for marked Schur graphs, cycle-product tests and trichotomy."""
from itertools import combinations
from random import Random


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def submasks(mask):
    s = mask
    while True:
        yield s
        if not s:
            break
        s = (s - 1) & mask


def minor(A, rows, cols):
    pivots = {}
    for i in bits(rows):
        w = A[i] & cols
        while w:
            pos = w.bit_length()
            if pos not in pivots:
                pivots[pos] = w
                break
            w ^= pivots[pos]
    return len(pivots) == rows.bit_count() == cols.bit_count()


def effective(A, R):
    n = len(A)
    zero = ((1 << n) - 1) ^ R
    positive = list(bits(R))
    variables = list(bits(zero))
    terms = [(w, sum((n+2)**k for k, v in enumerate(variables) if not w >> v & 1))
             for w in submasks(zero)]
    # Each entry is the sparse polynomial numerator of its rational edge weight.
    return [[frozenset(e for w, e in terms if minor(A, w | (1 << i), w | (1 << j)))
             for j in positive] for i in positive]


def multiply(values):
    result = {0}
    for terms in values:
        prod = set()
        for i in result:
            for j in terms:
                w = i+j
                if w in prod:
                    prod.remove(w)
                else:
                    prod.add(w)
        result = prod
    return result


def balanced(K, cycle):
    arcs = list(zip(cycle, cycle[1:] + cycle[:1]))
    return multiply(K[i][j] for i,j in arcs) == multiply(K[j][i] for i,j in arcs)


def split_unbalanced(K, cycle):
    assert not balanced(K, cycle)
    while True:
        chord = next(((i, j) for i in range(len(cycle)) for j in range(i+2, len(cycle))
                      if (i != 0 or j != len(cycle)-1)
                      and (K[cycle[i]][cycle[j]] or K[cycle[j]][cycle[i]])), None)
        if chord is None:
            return cycle
        i, j = chord
        first = cycle[j:] + cycle[:i+1]
        second = cycle[i:j+1]
        if K[cycle[i]][cycle[j]] and not balanced(K, first):
            cycle = first
        else:
            assert K[cycle[j]][cycle[i]] and not balanced(K, second)
            cycle = second


def all_cycles(K):
    # Enumeration is only used by the independent small-instance validator.
    def extend(start, path):
        for j, w in enumerate(K[path[-1]]):
            if not w:
                continue
            if j == start and len(path) >= 3:
                yield path
            elif j > start and j not in path:
                yield from extend(start, path + [j])
    for start in range(len(K)):
        yield from extend(start, [start])


def classify(A, R):
    K = effective(A, R)
    if any(K[i][i] for i in range(len(K))):
        return 'different'
    cycles = list(all_cycles(K))
    # On the undirected support, cycles sharing an edge belong to the same
    # biconnected block. Compute groups using ALL undirected cycles below.
    sym = [[K[i][j] or K[j][i] for j in range(len(K))] for i in range(len(K))]
    blocks = []
    for c in all_cycles(sym):
        edges = {tuple(sorted((i,j))) for i,j in zip(c, c[1:] + c[:1])}
        indices = [k for k,(es,odd) in enumerate(blocks) if es & edges]
        odd = bool(len(c) % 2)
        for k in reversed(indices):
            es, oldodd = blocks.pop(k)
            edges |= es
            odd |= oldodd
        blocks.append((edges, odd))
    obstructions = False
    for cycle in cycles:
        e = tuple(sorted(cycle[:2]))
        if not any(odd and e in es for es,odd in blocks) or balanced(K, cycle):
            continue
        hit = split_unbalanced(K, cycle)
        if len(hit) % 2:
            sites = list(bits(R))
            chosen = sum(1 << sites[i] for i in hit)
            zero = ((1 << len(A)) - 1) ^ R
            assert any(minor(A, w|chosen, w|chosen) for w in submasks(zero))
            return 'different'
        obstructions = True
    return 'even hole' if obstructions else 'constant'


def transversals():
    out = {'constant': 0, 'different': 0, 'even hole': 0}
    both = set()
    rng = Random(512)
    for n in range(2,7):
        for _ in range(70 if n < 6 else 24):
            A = [rng.randrange(1 << n) for _ in range(n)]
            if rng.randrange(3):
                A = [w & ~(1 << i) for i,w in enumerate(A)]
            feasible = [s for s in range(1<<n) if minor(A,s,s)]
            for R in range(1,1 << n) if n <= 4 else [rng.randrange(1,1 << n) for j in range(4)]:
                status = classify(A, R)
                different = any((s & R).bit_count() % 2 for s in feasible)
                assert status == 'even hole' or different == (status == 'different')
                out[status] += 1
                if status == 'even hole':
                    both.add(different)
    for A,expected in (([22,21,11,4,8],False), ([6,21,11,4,8],True)):
        assert classify(A,31) == 'even hole'
        out['even hole'] += 1
        K = effective(A,31)
        chosen = [1,4,3,2]
        assert split_unbalanced(K, chosen) == chosen
        assert [s for s in range(32) if s.bit_count()%2 and minor(A,s,s)] == ([31] if expected else [])
        both.add(expected)
    assert both == {False, True}
    return out


def factorization():
    n = 4
    arcs = [(i,j) for i in range(n) for j in range(n) if i != j]
    rng = Random(61)
    checks = 0
    for g in range(1 << len(arcs)):
        A = [(rng.randrange(2) << i) for i in range(n)]
        for k, (i,j) in enumerate(arcs):
            if g >> k & 1:
                A[i] |= 1 << j
        reach = [w | (1 << i) for i,w in enumerate(A)]
        for k in range(n):
            for i in range(n):
                if reach[i] >> k & 1:
                    reach[i] |= reach[k]
        components = set(sum(1 << j for j in range(n) if reach[i] >> j & reach[j] >> i & 1)
                         for i in range(n))
        feasible = {s for s in range(1 << n) if minor(A,s,s)}
        for cut in range(2, (1 << n)-1, 2):
            separates = all(not (cut & c) or not (c & ~cut) for c in components)
            factorizable = len({s & cut for s in feasible}) * len({s & ~cut for s in feasible}) == len(feasible)
            assert separates == factorizable
            checks += 1
    return checks


def double_border():
    rng = Random(632)
    cases = minors = 0
    for n in (3, 4, 5, 6, 7):
        for _ in range(40):
            H = [0]*n
            for i,j in combinations(range(n),2):
                if rng.randrange(2):
                    H[i] |= 1 << j
                    H[j] |= 1 << i
            u, v = [rng.randrange(1 << n) for _ in range(2)]
            A = [h ^ (v if u >> i & 1 else 0) for i,h in enumerate(H)]
            borders = [[h | ((w >> i & 1) << n) for i,h in enumerate(H)] + [w] for w in (u,v)]
            for s in range(1, 1 << n):
                if s.bit_count() % 2:
                    t = s | (1 << n)
                    assert minor(A,s,s) == all(minor(B,t,t) for B in borders)
                    minors += 1
            cases += 1
    return cases, minors


if __name__ == '__main__':
    print(transversals())
    print("SCC factorizations across cuts:", factorization())
    print("Alternating repairs and odd double-border comparisons:", double_border())
