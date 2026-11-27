"""Exact finite controls for guarded cubic parity contexts averaged on raw SAT bits."""

from functools import lru_cache
from itertools import combinations, product
from random import Random


EDGES = list(combinations(range(4), 2))
SCOPES = [[i for i, edge in enumerate(EDGES) if v in edge] for v in range(4)]
CHARGE = [1, 0, 0, 0]
ATOMS = [[w for w in product(range(2), repeat=3) if sum(w) % 2 == CHARGE[v]]
         for v in range(4)]
ZERO = (0,) * 7
ONE = (4,) + (0,) * 6
O, I = (ZERO,) * 8, (ONE,) * 8


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def squared(a, b):
    return sum((x-y)**2 for x, y in zip(a, b))


def frame(v, mask):
    coord = [mask.bit_count()] + [0]*6
    for k, w in enumerate(ATOMS[v]):
        if mask >> k & 1:
            for j, e in enumerate(SCOPES[v]):
                coord[1+e] += 1-2*w[j]
    return tuple(coord)


def local_cut_charts():
    checked = 0
    for missing in range(4):
        wanted = [q ^ (i == missing) for i, q in enumerate(CHARGE)]
        words = [w for w in product(range(2),repeat=6)
                 if all(sum(w[e] for e in s)%2 == q for s, q in zip(SCOPES,wanted))]
        assert len(words) == 8
        columns = {}
        for v in range(4):
            if v == missing:
                continue
            seen = [ATOMS[v].index(tuple(w[e] for e in SCOPES[v])) for w in words]
            for mask in range(16):
                p = frame(v, mask)
                column = sum(((mask >> a) & 1) << i for i,a in enumerate(seen))
                assert columns.setdefault(p,column) == column
        for a,b in combinations(columns,2):
            # Frame coordinates are scaled by four; there are eight classical words.
            assert squared(a,b) == 2*(columns[a]^columns[b]).bit_count()
            checked += 1
    return checked


@lru_cache(None)
def rect_table(a,b):
    c = tuple(x+y for x,y in zip(a,b))
    assert dot(a,b) == 0 and dot(c,c) == 4*c[0]
    for mid,left,right in ((a,ZERO,c), (b,ZERO,c), (ZERO,a,b), (c,a,b)):
        assert squared(left,mid)+squared(mid,right) == squared(left,right)
    return c


def add_labels(a,b):
    return tuple(rect_table(x,y) for x,y in zip(a,b))


def compiled_group(false_patterns):
    """All formulas here use independent groups of three raw variables."""
    labels = {O,I}
    gates = 0
    def total(parts):
        nonlocal gates
        v = parts[0]
        for x in parts[1:]:
            v = add_labels(v,x)
            labels.add(v)
            gates += 1
        return v
    single = [tuple(ONE if row==i else ZERO for row in range(8)) for i in range(8)]
    labels.update(single)
    for excluded in false_patterns:
        assert total(single)==I
        for j in range(3):
            actual = tuple(ONE if row>>j & 1 else ZERO for row in range(8))
            assert total([single[i] for i in range(8) if i>>j & 1]) == actual
        shared = {}
        for v in range(4):
            atom = [tuple(frame(v,1<<i) if row==excluded else ZERO for row in range(8))
                    for i in range(4)]
            labels.update(atom)
            assert total(atom)==single[excluded]
            for j,e in enumerate(SCOPES[v]):
                edge = total([atom[i] for i,w in enumerate(ATOMS[v]) if w[j]])
                assert shared.setdefault(e,edge)==edge
    return sorted(labels), gates


def boolean_projection():
    projected = 0
    for g in range(2):
        survivors = []
        for ew in product(range(2),repeat=6):
            ok = True
            for v, scope in enumerate(SCOPES):
                # Enumerate every possible flag pattern summing to the gate.
                found = False
                for flags in product(range(2),repeat=4):
                    if sum(flags)==g:
                        actual = [sum(a*w[j] for a,w in zip(flags,ATOMS[v])) for j in range(3)]
                        found |= actual == [ew[e] for e in scope]
                ok &= found
            if ok:
                survivors.append(ew)
            projected += 1
        assert survivors == ([] if g else [(0,)*6])
    # Independent rectangle truth table of the signed NAE constraints.
    for a,b,c in product(range(2),repeat=3):
        holds = all(m in (u,v) for m,u,v in ((a,0,c),(b,0,c),(0,a,b),(c,a,b)))
        assert holds == (a+b==c)
    return projected


def points(group):
    return [(i,a) for i, items in enumerate(group) for a in items
            if i == 0 or (a != O and a != I)]


@lru_cache(None)
def distance(p,q):
    i, a = p
    j, b = q
    # Integer squared distance in units of 1/2048.
    if i==j:
        return 16*sum(squared(x,y) for x,y in zip(a,b))
    return 2*sum(squared(x,y) for x in a for y in b)


def witness_bit(point):
    a = point[1][0]
    assert a in (ZERO, ONE)
    return int(a == ONE)


def subtract_cut(pts):
    costs = [[distance(p,q) - (witness_bit(p)^witness_bit(q)) for q in pts] for p in pts]
    assert all(costs[i][j] > 0 for i,j in combinations(range(len(pts)),2))
    inequalities = 0
    for i,j,k in combinations(range(len(pts)),3):
        sides = costs[i][j],costs[j][k],costs[k][i]
        assert 2*max(sides)<=sum(sides)
        inequalities += 3
    return inequalities


def exact_cut_margin(group):
    # All four raw groups have the same set of local labels. For a point in a
    # group represented only once in a triangle, a cross-group distance uses
    # just the mean feature vector (norm squared is its first coordinate / 4).
    avg = [tuple(map(sum,zip(*a))) for a in group]
    bits = [int(a[0]==ONE) for a in group]
    pool = range(len(group))
    unique = {}
    for j in pool:
        unique.setdefault((avg[j],bits[j]),j)
    compressed = tuple(unique.values())
    same = [[distance((0,p),(0,q)) for q in group] for p in group]
    cross = [[64*(x[0]+y[0])-4*dot(x,y) for y in avg] for x in avg]
    for i in pool:
        for j in pool:
            assert (same[i][j]==0) == (i==j)
            assert (cross[i][j]==0) == (i==j and group[i] in (O,I))
    minimum = 4096
    checked = 0
    # Negative cut slack cannot occur. Only slack-two cases can lower the
    # ordinary metric slack, including coincident endpoints to test distance.
    for gi, gj, gk in ((0,0,0),(0,0,1),(0,1,0),(0,1,1),(0,1,2)):
        layout = gi,gj,gk
        lists = [pool if layout.count(c)>1 else compressed for c in layout]
        ij = same if gi==gj else cross
        ik = same if gi==gk else cross
        jk = same if gj==gk else cross
        for bit in (0,1):
            mids = [i for i in lists[0] if bits[i]==bit]
            left = [j for j in lists[1] if bits[j]!=bit]
            right = [k for k in lists[2] if bits[k]!=bit]
            checked += len(mids)*len(left)*len(right)
            for i in mids:
                for j in left:
                    slack = ij[i][j]+min(ik[i][k]-jk[j][k] for k in right)
                    minimum = min(minimum,slack)
    assert minimum>=2
    return checked,minimum # exact admissible weight = minimum / 4096


def psd_control(raw_words):
    # Pure scalar characters of all four disjoint triple tables, with their
    # repeated empty character counted just once. Witness is the all-zero word.
    masks = {m << (3*i) for i in range(4) for m in range(8)}
    assert len(masks)==29
    values = []
    for blocks in raw_words:
        word = sum(w << (3*i) for i,w in enumerate(blocks))
        character_sum = sum((-1)**((word&m).bit_count()%2) for m in masks)
        # Four named pure first-pattern flags and the identity span this vector.
        assert character_sum == 8*sum(w==0 for w in blocks)-3
        values.append(character_sum)
    assert values[0] == 29 and sum(x*x for x in values)==len(values)*29
    return len(masks),sum(x*x for x in values)


def control():
    # The NO has every possible raw clause on a proper triple. The sparse YES
    # forbids the seven nonzero triples separately on each of four raw groups.
    no_group, no_gates = compiled_group(range(8))
    yes_group, yes_gates = compiled_group(range(1,8))
    assert all(any(raw==p for p in range(8)) for raw in range(8))
    raw_words = [tuple((word >> (3*i)) & 7 for i in range(4)) for word in range(1<<12)]
    witnesses = [raw for raw in raw_words if all(not x for x in raw)]
    assert witnesses == [(0,)*4] and 2048<len(raw_words)
    for p in yes_group:
        assert p[0] in (ZERO,ONE)
    # Within each group the explicit conditional vectors distinguish exactly
    # the zero-distance classes. Between independent groups, only constants
    # may coincide. The endpoints are the only constant vectors in this case.
    assert [p for p in yes_group if len(set(p))==1] == [O,I]
    no_pairs = sum(distance((0,p),(0,q))>0 for p,q in combinations(no_group,2))
    assert no_pairs==len(no_group)*(len(no_group)-1)//2

    rng = Random(74216)
    samples = [(0,O),(0,I)]
    for i in range(4):
        samples += [(i,a) for a in rng.sample([p for p in yes_group if p not in (O,I)],8)]
    pairs = rng.sample(list(combinations(samples,2)),30)
    for p,q in pairs:
        i,a=p
        j,b=q
        direct = sum(squared(a[raw[i]],b[raw[j]]) for raw in raw_words)
        assert direct*128==distance(p,q)*len(raw_words)
    one_clause, _ = compiled_group([7])
    all_small = subtract_cut(points([one_clause]))
    sampled = subtract_cut(samples)
    # The full 12-bit coefficient uses these checked local certificates: at
    # most three groups are queried by a triangle, and at raw value zero in
    # those groups its three events are exactly the three displayed cut bits.
    cylinder = min(sum(all(row[i]==0 for i in indices) for row in raw_words)
                   for indices in combinations(range(4),3))
    assert cylinder*512==len(raw_words)
    assert all(2**(3*len(indices)) <= 512 for size in range(4)
               for indices in combinations(range(4),size))
    return ((no_gates,4*yes_gates), (len(no_group),len(points([yes_group]*4))),
            (len(pairs),len(raw_words),cylinder), (all_small,sampled),
            exact_cut_margin(yes_group), psd_control(raw_words))


if __name__ == '__main__':
    print('Missing-context exact pair comparisons:', local_cut_charts())
    print('Guarded Boolean edge projections:', boolean_projection())
    gates, coords, raw, triangles, margin, psd = control()
    print('NO and 12-bit YES disjoint sums, quotient locations:', gates, coords)
    print('Direct raw distance sums, assignments, minimum three-group cylinder:',raw)
    print('All one-clause and sampled 12-bit subtracted triangle checks:', triangles)
    print('Exhaustive group-symmetry cut slack checks, exact margin numerator /4096:', margin)
    print('Scalar character rank and total squared evaluation-kernel norm:',psd)


def landmark_comparisons():
    # Test every named location in the four-group control against all
    # eight scalar pattern events in each of the other independent groups.
    block, _ = compiled_group(range(1,8))
    flags = [tuple(ONE if k == i else ZERO for k in range(8)) for i in range(8)]
    named = points([block]*4)
    comparisons = 0
    for landmark in named:
        for group in range(4):
            if group == landmark[0]:
                continue
            assert len({distance((group, a), landmark) for a in flags}) == 1
            comparisons += len(flags)
    return comparisons


if __name__ == '__main__':
    print('Named-landmark distances to independent scalar flags:', landmark_comparisons())
