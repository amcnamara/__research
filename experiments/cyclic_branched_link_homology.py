"""Compute twists on the actual branched page from a lifted planar rotation system."""
from collections import deque
from itertools import combinations
from math import gcd

from cyclic_euler_norms import bits, compile_cyclic, gcdbin


def face_orbits(rotation):
    successor = {d: row[(j+1) % len(row)]
                 for row in rotation for j, d in enumerate(row)}
    seen = set()
    faces = []
    for first in successor:
        if first in seen:
            continue
        face = []
        d = first
        while d not in seen:
            face.append(d)
            seen.add(d)
            d = successor[d ^ 1]
        assert d == first
        faces.append(face)
    return faces


def page(order, taps, full=False):
    h = len(taps) + 1 + ((len(taps)+1) % 2)
    terms = list(taps) + [0] * h
    m = 2 * len(terms)
    ab = list(range(m))
    a_test = [m, m+1]
    b_test = [m+2, m+3]
    cycles = [ab+a_test, ab+b_test, a_test, b_test]
    offsets = [[0] * (m+2), [u+i for u in terms for i in (0, 1)]+[0, 0],
               [0, 1], [0, 1]]
    return page_from_curves(order,cycles,offsets,m+4,2,full)


def page_from_curves(order,cycles,offsets,corner_count,original_count,full):
    """Return the cover of a curve spine, including its optional branched caps."""
    corners = [[] for _ in range(corner_count)]
    edge_info = []
    for c, vertices in enumerate(cycles):
        start = len(edge_info)
        for i, v in enumerate(vertices):
            j = (i+1) % len(vertices)
            edge = start+i
            edge_info.append((v, vertices[j], offsets[c][j]-offsets[c][i],
                              c, offsets[c][i]))
            corners[v].append((2*edge, 2*(start+(i-1) % len(vertices))+1))
    rotation = []
    for v, pairs in enumerate(corners):
        (p, p_back), (q, q_back) = pairs
        if v % 2:
            q, q_back = q_back, q
        rotation.append([p,q,p_back,q_back])
    # One loop in an exterior corner creates a spare puncture. The other face
    # through the corner is designated exterior in this combinatorial model.
    e = len(edge_info)
    rotation[0][1:1] = [2*e, 2*e+1]
    edge_info.append((0,0,0,4,0))
    faces = face_orbits(rotation)
    assert len(rotation) - len(edge_info) + len(faces) == 2
    exterior = next(row for row in faces if len(row)>1 and any(d//2==e for d in row))
    old = sum((1 if d%2==0 else -1)*edge_info[d//2][2] for d in exterior)
    sign = next(1 if d%2==0 else -1 for d in exterior if d//2==e)
    edge_info[-1] = (0,0,((1-old)*sign) % order,4,0)
    boundary = [sum((1 if d%2==0 else -1)*edge_info[d//2][2] for d in row)
                % order for row in faces]
    assert sum(boundary)%order == 0 and boundary[faces.index(exterior)] == 1
    if full:
        # Split every inner face into two punctures of unit meridian weight.
        # A positively oriented new loop of gain -u has a monogon of gain u.
        where = {d:v for v,row in enumerate(rotation) for d in row}
        ext_dart = exterior[0]
        for face, old_weight in zip(faces,boundary):
            if face==exterior:
                continue
            u = next(j for j in range(order)
                     if gcd(j,order)==1 and gcd(old_weight-j,order)==1)
            d = face[0]^1
            v = where[d]
            index = rotation[v].index(d)+1
            e = len(edge_info)
            rotation[v][index:index] = [2*e, 2*e+1]
            edge_info.append((v,v,-u,4,0))
        faces = face_orbits(rotation)
        boundary = [sum((1 if d%2==0 else -1)*edge_info[d//2][2] for d in row)
                    % order for row in faces]
        assert all(gcd(w,order)==1 for w in boundary)
        assert boundary[next(i for i,r in enumerate(faces) if ext_dart in r)]==1
    lifted = []
    for base_row in rotation:
        for sheet in range(order):
            row = []
            for dart in base_row:
                edge, back = divmod(dart,2)
                gain = edge_info[edge][2]
                start_sheet = (sheet - back*gain) % order
                row.append(2*(edge*order+start_sheet)+back)
            lifted.append(row)
    # Each face upstairs caps to one disk (also cap the unique exterior
    # boundary, which does not change its first homology).
    face_count = len(face_orbits(lifted))
    assert face_count == sum(gcd(w,order) for w in boundary)
    closed_dimension = 2 - (len(lifted) - len(edge_info)*order + face_count)
    curve_id = []
    for _, _, _, c, offset in edge_info:
        curve_id.extend(c*order+(sheet-offset)%order if c<original_count else -1
                        for sheet in range(order))
    return lifted, curve_id, closed_dimension


def bouquet(rotation):
    """Order the surviving edge ends around the regular neighborhood of a tree."""
    where = {d:v for v,row in enumerate(rotation) for d in row}
    nxt = {d:row[(i+1)%len(row)] for row in rotation for i,d in enumerate(row)}
    tree = set()
    seen = {0}
    todo = deque([0])
    while todo:
        v = todo.popleft()
        for d in rotation[v]:
            w = where[d^1]
            if w not in seen:
                seen.add(w)
                tree.add(d//2)
                todo.append(w)
    assert len(seen)==len(rotation)
    first = next(d for d in nxt if d//2 not in tree)
    word = []
    d = first
    while True:
        word.append(d)
        d = nxt[d]
        while d//2 in tree:
            d = nxt[d^1]
        if d==first:
            break
    assert len(word)==len(nxt)-2*len(tree)
    return word


def pairing_rows(word, curve_id, order, families=2):
    """Pair each basis chord of the bouquet with every lifted original curve."""
    r = families*order
    partial = [0]*r
    tails = {}
    for d in word:
        edge, back = divmod(d,2)
        value = curve_id[edge]
        if back==0:
            if value>=0:
                partial[value]+=1
            tails[d] = partial.copy()
        else:
            tails[d] = partial.copy()
            if value>=0:
                partial[value]-=1
    assert partial == [0]*r
    rows = [[b-a for a,b in zip(tails[d],tails[d^1])]
            for d in word if d%2==0]
    mutual = [[0]*r for _ in range(r)]
    for d, row in zip((z for z in word if z%2==0),rows):
        k = curve_id[d//2]
        if k>=0:
            mutual[k] = [x+y for x,y in zip(mutual[k],row)]
    assert all(mutual[i][j]==-mutual[j][i] for i in range(r) for j in range(r))
    return rows, mutual


def row_basis(rows, p):
    pivots = {}
    for row in rows:
        x = [a%p for a in row]
        for j,v in enumerate(x):
            if not v:
                continue
            if j not in pivots:
                inv = pow(v,-1,p)
                pivots[j] = [(inv*a)%p for a in x]
                break
            y = pivots[j]
            for k in range(j,len(x)):
                x[k] = (x[k]-v*y[k])%p
    return list(pivots.values())


def dyadic_rows(rows, modulus):
    """Unimodular row reduction with minimum-valuation pivots over Z/2^k."""
    active = [[v % modulus for v in row] for row in rows]
    if not active:
        return [], []
    available = set(range(len(active[0])))
    retained, valuations = [], []
    while active and available:
        # Find the least power of two dividing a nonzero residual entry.
        pivot = min(((v & -v, i, j) for i,row in enumerate(active)
                     for j in available if (v := row[j])), default=None)
        if pivot is None:
            break
        power,i,j = pivot
        row = active.pop(i)
        inv = pow(row[j]//power,-1,modulus)
        row = [(v*inv)%modulus for v in row]
        for i,other in enumerate(active):
            factor = other[j]//power
            if factor:
                active[i] = [(x-factor*y)%modulus for x,y in zip(other,row)]
        retained.append(row)
        valuations.append(power.bit_length()-1)
        available.remove(j)
    return retained,valuations


def twist_image(probes, mutual, order, p):
    # A homology class pairs with the 2N curves by a row x. Apply T^-1_b,
    # T^-1_a, T_b,T_a in temporal order, retaining all curve coefficients.
    # Pairing the resulting difference with all bouquet generators kills
    # exactly the boundary radical, giving the rank on the capped surface.
    result = []
    for x in probes:
        x = x.copy()
        coeff = [0]*(2*order)
        for start,sign in ((order,-1),(0,-1),(order,1),(0,1)):
            for j in range(start,start+order):
                v = (sign*x[j])%p
                if not v:
                    continue
                coeff[j] += v
                x = [(u+v*t)%p for u,t in zip(x,mutual[j])]
        result.append([sum(c*t for c,t in zip(coeff,y))%p for y in probes])
    return result


def test(order,taps, primes=(2,101), full=False):
    rotation, owners, surface_rank = page(order,taps,full)
    rows, mutual = pairing_rows(bouquet(rotation),owners,order)
    h=len(taps)+1+((len(taps)+1)%2)
    terms=list(taps)+[0]*h
    expected = [0]*order
    for u in terms:
        expected[u%order]+=1
        expected[(u+1)%order]-=1
    matrix = [[expected[(i-j)%order] for j in range(order)] for i in range(order)]
    actual = [r[order:] for r in mutual[:order]]
    assert actual==matrix or actual==[[-x for x in r] for r in matrix]
    for p in primes:
        image = twist_image(row_basis(rows,p),mutual,order,p)
        rank = len(row_basis(image,p))
        assert rank == 2*len(row_basis(matrix,p)) <= surface_rank
        if p==2:
            gcd_dim=gcdbin(sum(1<<e for e in taps),(1<<order)|1).bit_length()-1
            assert rank==2*(order-1-gcd_dim)
    return len(primes)


def test_smith(order,taps):
    modulus=256
    rotation,owners,_=page(order,taps)
    rows,mutual=pairing_rows(bouquet(rotation),owners,order)
    probes,_=dyadic_rows(rows,modulus)
    image=twist_image(probes,mutual,order,modulus)
    _,actual=dyadic_rows(image,modulus)
    h=len(taps)+1+((len(taps)+1)%2)
    f=[[h*(i==j)+int((i-j)%order in taps)
        for j in range(order)] for i in range(order)]
    _,expected=dyadic_rows(f,modulus)
    # F(1) is odd, so removing the augmentation character removes one unit.
    expected.remove(0)
    assert sorted(actual)==sorted(expected+expected)
    return max(expected,default=0)


def hidden_units(n,weights,b):
    v = next(x%n for x in weights if x%n)
    g = gcd(v,n)
    units = set()
    if g>b:
        return units
    for y in range(-(b//g), b//g+1):
        if not y:
            continue
        u = (y*pow(v//g,-1,n//g)) % (n//g)
        for k in range(g):
            cand = u+k*(n//g)
            if gcd(cand,n)==1 and all(min(z*cand%n,-z*cand%n)<=b for z in weights):
                units.add(cand)
    return units


if __name__=="__main__":
    total = 0
    for n in (3,5,7,9):
        for k in (1,3):
            for taps in combinations(range(n),k):
                total += test(n,taps)
    formula_cases = 0
    for clauses in ([], [(1,)], [()], [(1,),(-1,)]):
        f,n,_,c=compile_cyclic(1,clauses)
        witness_count = sum(all(any((lit>0)==bool(x) for lit in clause)
                                for clause in clauses) for x in range(2))
        assert gcdbin(f,(1<<n)|1).bit_length()-1==c*witness_count
        total += test(n,tuple(bits(f)))
        formula_cases += 1
    smith_cases=[(n,t) for n in (3,5,7,9)
                 for t in ((0,),(1,),(0,1,2),(0,1,n-1))]
    smith_cases += [(7,(0,1,3)),(15,(0,1,4)),(21,(0,3,9))]
    valuations=[test_smith(n,t) for n,t in smith_cases]
    full_cases=0
    for n,taps in ((3,[0]),(5,[0,1,2]),(7,[0,1,3]),(9,[2]),
                   (15,[0,1,4]),(21,[0,3,9])):
        total += test(n,taps,full=True)
        full_cases+=1
    heights = 0
    for n in range(3,30,2):
        for v in range(1,n):
            weights=(v,(2*v+1)%n,0)
            for b in range(1,5):
                found = hidden_units(n,weights,b)
                expected={u for u in range(n) if gcd(u,n)==1 and
                          all(min(z*u%n,-z*u%n)<=b for z in weights)}
                assert found==expected
                heights += 1
    print(f"{total} lifted four-twist ranks, {formula_cases} CE formulas, "
          f"{full_cases} fully ramified covers, {len(smith_cases)} Smith tests mod 256 (max valuation {max(valuations)}), "
          f"{heights} hidden-height unit searches")
