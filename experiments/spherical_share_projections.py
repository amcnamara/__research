"""Spherical face identities and tracial share readout using exact arithmetic."""

from collections import deque
from fractions import Fraction
from itertools import combinations, product


def reduce_word(word):
    result = []
    for e in word:
        if result and result[-1] == -e:
            result.pop()
        else:
            result.append(e)
    return result


def sphere(k):
    perimeter = ([(i, 0) for i in range(k)] + [(k-1, j) for j in range(1,k)]
                 + [(i,k-1) for i in range(k-2,-1,-1)]
                 + [(0,j) for j in range(k-2,0,-1)])
    faces = []
    for i, j in product(range(k-1),repeat=2):
        corners = [(i,j),(i+1,j),(i+1,j+1),(i,j+1)]
        for sheet in range(2):
            faces.append([(sheet,)+x for x in (corners if not sheet else corners[::-1])])
    for a,b in zip(perimeter,perimeter[1:]+perimeter[:1]):
        faces.append([(0,)+b,(0,)+a,(1,)+a,(1,)+b])
    edges = {}
    rotations = {}
    for face in faces:
        for i,v in enumerate(face):
            u,w = face[i-1],face[(i+1)%len(face)]
            edges.setdefault(tuple(sorted((v,w))), len(edges)+1)
            rotations.setdefault(v,{})[u] = w
    assert len(rotations)-len(edges)+len(faces) == 2
    star = {}
    for v,cycle in rotations.items():
        start = min(cycle)
        u = start
        star[v] = []
        while True:
            e = edges[tuple(sorted((u,v)))]
            star[v].append(e if v < u else -e)
            u = cycle[u]
            if u == start:
                break
        assert len(star[v]) == len(cycle) in (3,4)
    return rotations, star


def face_identity(rotations, star, root):
    todo = deque([root])
    seen = {root}
    word = list(star[root])
    product_of_faces = list(word)
    steps = 1
    while todo:
        v = todo.popleft()
        for u in rotations[v]:
            if u in seen:
                continue
            seen.add(u)
            todo.append(u)
            e, = (x for x in star[v] if -x in star[u])
            pos = word.index(e)
            j = star[u].index(-e)
            detour = star[u][j+1:]+star[u][:j]
            prefix = word[:pos]
            assert len(prefix) <= 4*len(star)
            conjugate = prefix + detour + [-e] + [-x for x in reversed(prefix)]
            product_of_faces = reduce_word(conjugate+product_of_faces)
            word[pos:pos+1] = detour
            assert product_of_faces == reduce_word(word)
            steps += 1
    assert steps == len(star) and not product_of_faces
    return steps


def chart_controls(k, rotations):
    vertices = set(rotations)
    count = 0
    for deleted in combinations(sorted(vertices),2):
        available = vertices - set(deleted)
        first = next(iter(available))
        reached = {first}
        todo = [first]
        while todo:
            v = todo.pop()
            for u in rotations[v].keys() & available - reached:
                reached.add(u)
                todo.append(u)
        assert available == reached
        count += 1
    # A larger scope traps an interior star off its intact line component.
    v = (0,k//2,k//2)
    deleted = set(rotations[v])
    rows = {i for sheet,i,j in deleted}
    cols = {j for sheet,i,j in deleted}
    todo = [u for u in vertices if u[1] not in rows or u[2] not in cols]
    reached = set(todo)
    while todo:
        u = todo.pop()
        for w in rotations[u].keys()-deleted-reached:
            reached.add(w)
            todo.append(w)
    assert v in vertices-reached and all(i in rows and j in cols for _,i,j in vertices-reached)
    return count


ID = (1,0,0,1)


def add(a,b):
    return tuple(x+y for x,y in zip(a,b))


def scale(t,a):
    return tuple(t*x for x in a)


def mul(a,b):
    return (a[0]*b[0]+a[1]*b[2],a[0]*b[1]+a[1]*b[3],
            a[2]*b[0]+a[3]*b[2],a[2]*b[1]+a[3]*b[3])


def norm2(a):
    return sum(x*x for x in a)*Fraction(1,2)


def ops(p):
    return (add(ID,scale(-1,p)),p)


def trace(a):
    return (a[0]+a[3])*Fraction(1,2)


def check_measurements():
    vectors = [(0,1,1),(1,0,1),(3,4,5),(5,12,13),(4,-3,5)]
    ps = [tuple(Fraction(x,k*k) for x in (a*a,a*b,a*b,b*b)) for a,b,k in vectors]
    assert all(mul(p,p)==p for p in ps)
    sequences = 0
    for p,q in product(ps, repeat=2):
        swapped = sum(norm2(add(mul(x,y),scale(-1,mul(y,x)))) for x,y in product(ops(p),ops(q)))
        assert swapped == 4*norm2(add(mul(p,q),scale(-1,mul(q,p))))
    for order in (ps, ps[::-1], [ps[0],ps[2],ps[1],ps[4]]):
        words = {():ID}
        for p in order:
            words = {a+(bit,):mul(e,w) for a,w in words.items() for bit,e in enumerate(ops(p))}
        law = {a:norm2(w) for a,w in words.items()}
        assert sum(law.values()) == 1
        for prefix_size in range(4):
            for prefix in product(range(2),repeat=prefix_size):
                for mask in range(1<<len(order)):
                    expected = sum(prob*(-1)**sum(x for i,x in enumerate(a) if mask>>i&1)
                                   for a,prob in law.items() if a[:prefix_size]==prefix)
                    state = ID
                    for i,p in enumerate(order):
                        possible = (prefix[i],) if i<prefix_size else (0,1)
                        accum = (0,)*4
                        for x in possible:
                            e = ops(p)[x]
                            accum = add(accum,scale((-1)**(x*(mask>>i&1)),mul(e,mul(state,e))))
                        state = accum
                    assert trace(state) == expected
                    sequences += 1
    return sequences


if __name__ == '__main__':
    identities = deletions = 0
    for k in (4,5,7):
        rotations, star = sphere(k)
        for root in sorted(star):
            identities += face_identity(rotations,star,root)
        deletions += chart_controls(k,rotations)
    print('Conjugated face insertions and two-host complements:', identities, deletions)
    print('Exact signed conditional measurement means:', check_measurements())
