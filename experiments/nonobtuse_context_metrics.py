"""Exact metric, contextual pair law, and marked nonsplittability checks."""

from collections import Counter
from itertools import combinations, permutations, product

from contextual_plane_relaxation import BITS3, ZERO, add, mul, square_contexts, trace
from planar_contextual_exact_one import A, base


def context_blocks():
    patterns, atoms, scopes, tables = [], [], [], []
    for scope, _, _, sectors in square_contexts():
        legal = [(word, matrix) for word, matrix in zip(BITS3, sectors) if trace(matrix)]
        patterns.append([dict(zip(scope, word)) for word, matrix in legal])
        atoms.append([matrix for word, matrix in legal])
        scopes.append(set(scope))
        block = []
        for mask in range(16):
            value = ZERO
            for i, matrix in enumerate(atoms[-1]):
                if mask >> i & 1:
                    value = add(value, matrix)
            block.append(value)
        tables.append(block)
    return patterns, atoms, scopes, tables


def pair_laws(patterns, atoms, scopes):
    comparisons = 0
    for chosen in combinations(range(6), 3):
        legal = []
        for labels in product(range(4), repeat=3):
            compatible = all(patterns[a][labels[i]][s] == patterns[b][labels[j]][s]
                             for (i,a),(j,b) in combinations(enumerate(chosen), 2)
                             for s in scopes[a] & scopes[b])
            if compatible:
                legal.append(labels)
        for (i,a),(j,b) in combinations(enumerate(chosen), 2):
            freq = Counter((row[i],row[j]) for row in legal)
            for x,y in product(range(4), repeat=2):
                assert freq[x,y]*256 == len(legal)*trace(mul(atoms[a][x], atoms[b][y]))
                comparisons += 1
    return comparisons



def five_context_charts(tables):
    scopes = [scope for scope, parity, observables, sectors in square_contexts()]
    target = tuple(int(i == 5) for i in range(6))
    legal = [[w for w in BITS3 if sum(w) % 2 == target[i]] for i in range(6)]
    sizes = []
    moment_checks = 0
    for missing in range(6):
        altered = [p ^ int(i == missing) for i,p in enumerate(target)]
        words = [w for w in product((0,1), repeat=9)
                 if all(sum(w[j] for j in scope) % 2 == p for scope,p in zip(scopes,altered))]
        assert len(words) == 16
        indicators = {}
        for i in range(6):
            if i == missing:
                continue
            for mask, matrix in enumerate(tables[i]):
                column = 0
                for k,w in enumerate(words):
                    atom = legal[i].index(tuple(w[j] for j in scopes[i]))
                    column |= ((mask >> atom) & 1) << k
                assert indicators.setdefault(matrix, column) == column
        assert len(indicators) == 60
        for (p,u),(q,v) in combinations(indicators.items(),2):
            # The columns have 16 entries; d(p,q) equals raw distance / 256.
            assert 16*(u^v).bit_count() == sum((x-y)**2 for x,y in zip(p,q))
            moment_checks += 1
        sizes.append(len(indicators))
    return sizes, moment_checks


def six_label_laws(patterns, atoms, scopes):
    # Collected entries equal 64 times the normalized squared distance.
    distances = {}
    for c1,c2 in combinations(range(6),2):
        for a,b in product(range(4),repeat=2):
            raw = sum((x-y)**2 for x,y in zip(atoms[c1][a],atoms[c2][b]))
            assert raw % 4 == 0
            distances[c1,c2,a,b] = raw // 4
    pairs = list(combinations(range(6),2))
    seen = {}
    cases = 0
    for chosen in product(range(4),repeat=6):
        signs = []
        for i,j in product(range(3),repeat=2):
            common, = scopes[i] & scopes[j+3]
            signs.append(patterns[i][chosen[i]][common] ^ patterns[j+3][chosen[j+3]][common])
        key = tuple(signs)
        want = tuple(distances[i,j,chosen[i],chosen[j]] for i,j in pairs)
        assert seen.setdefault(key,want) == want
        cases += 1
    for mask, want in seen.items():
        # The 16 common-sign draws contribute zero distances to the 64-trial law.
        got = [0]*len(pairs)
        for order in permutations(range(3)):
            for row in product((0,1),repeat=3):
                col = [0]*3
                for i,j in enumerate(order):
                    col[j] = row[i]^mask[3*i+j]
                bits = row+tuple(col)
                for k,(i,j) in enumerate(pairs):
                    got[k] += int(bits[i] != bits[j])
        assert tuple(got) == want
    # All cross signs incompatible. With anchor 0 the events each have
    # mass 1/4, and within-side mass 1/16 on each of three pairs.
    assert seen[(1,)*9] == tuple(24 if i//3 == j//3 else 32 for i,j in pairs)
    for c,row in enumerate(((1,1,0),(0,0,0),(0,0,0),(0,1,1),(0,1,1),(1,1,1))):
        assert any(tuple(w[j] for j in sorted(w)) == row for w in patterns[c])
    assert 2*(3*4-3)>16
    return cases,len(seen),len(seen)*len(pairs)

def tight_triangles(points):
    # Matrices are 8P, so these distances are 256 times normalized HS squared distance.
    d = [[sum((x-y)**2 for x,y in zip(a,b)) for b in points] for a in points]
    tight = []
    comparisons = 0
    for j,row in enumerate(d):
        for i,k in combinations(range(len(d)),2):
            if j in (i,k):
                continue
            slack = row[i]+row[k]-d[i][k]
            assert slack >= 0
            if slack == 0:
                tight.append((j,i,k))
            comparisons += 1
    return tight, comparisons


def truth_column(index, n):
    run = 1 << index
    block = ((1 << run)-1) << run
    width = 2*run
    while width < 1 << n:
        block |= block << width
        width *= 2
    return block


def small_mark_test(tables):
    # First two entries are fixed at zero and one. The rest are mask labels
    # from the lexicographically ordered four parity-compatible outcomes.
    chosen = ((0,0),(0,15),(0,12),(0,10),(0,9),(0,4),(1,1),(1,4),(2,12),(2,6),
              (2,5),(4,1),(4,4),(5,1),(0,13),(1,7),(2,13),(2,14),(3,8),(3,13),(5,11))
    pts = [tables[c][mask] for c,mask in chosen]
    assert len(set(pts)) == len(pts)
    forced, _ = tight_triangles(pts)
    n = len(pts)-2
    full = (1 << (1 << n))-1
    cols = [0, full] + [truth_column(i, n) for i in range(n)]
    violations = [(frozenset((m,l,r)), (cols[m]^cols[l]) & (cols[m]^cols[r]))
                  for m,l,r in forced]
    def survivors(removed):
        words = full
        for support, mask in violations:
            if removed not in support:
                words &= ~mask
        return words
    assert survivors(None) == 0
    assert all(survivors(i) for i in range(2,len(pts)))
    return len(pts),len(forced),1<<n


def addition_control(tables):
    def holds(middle, left, right):
        return middle == left or middle == right
    for x,y,z in product(range(2),repeat=3):
        ok = all((holds(x,0,z), holds(y,0,z), holds(0,x,y), holds(z,x,y)))
        assert ok == (x+y == z)
    projectors, clauses = base()
    catalogue = set(sum(tables, []))
    tight_rows = 0
    for row in clauses:
        p,q,r = [projectors[s] for s in row]
        u = add(p,q)
        assert u in catalogue
        for left,right,target in ((p,q,u),(u,r,A)):
            assert add(left,right)==target and mul(left,right)==ZERO
            tight_rows += 4
    return tight_rows


if __name__ == '__main__':
    patterns, atoms, scopes, blocks = context_blocks()
    points = list(dict.fromkeys(sum(blocks,[])))
    tight, all_count = tight_triangles(points)
    print('Distinct locations, squared-distance triangle inequalities and tight ones:',
          len(points),all_count,len(tight))
    print('Pair marginals reproduced by the three-context laws:',pair_laws(patterns,atoms,scopes))
    print('Five-context chart sizes and pairwise comparisons:',five_context_charts(blocks))
    print('Six-atom choices, distinct compatibility patterns and checked distances:',
          six_label_laws(patterns,atoms,scopes))
    print('Small strict metric labels, tight triples and rejected marked words:',small_mark_test(blocks))
    print('Prescribed right triangles in the compiled square control:',addition_control(blocks))
