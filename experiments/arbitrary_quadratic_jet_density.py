"""Compare shared-core degree-two cofactor formulas to direct determinants."""
from itertools import combinations
from random import Random

from first_jet_density import cofactors, combine, dot, rank
from joint_quadratic_envelope import fuser
from typed_jet_density import reducer, solve


def basis(vectors):
    answer = []
    for vector in vectors:
        if rank(answer + [vector]) > len(answer):
            answer.append(vector)
    return answer


def column(rows, idx):
    return sum(((x >> idx) & 1) << i for i, x in enumerate(rows))


def core_response(omissions, tags, removed, last):
    total = 0
    for omit in omissions:
        if all(b in omit for b in removed):
            cols = [tags[b] for b in omit if b not in removed] + list(last)
            total ^= rank(cols) == len(cols)
    return total


def single_instance(rng, s, m, forced_deficiency):
    n = s + m
    big = 2*s + m
    outside_rank = n-1-forced_deficiency
    if not 0 <= outside_rank <= m:
        return None
    outside = [rng.randrange(1 << outside_rank) for _ in range(m)]
    core = [rng.randrange(1 << (n-1)) for _ in range(2*s)]
    aug = outside+core
    if rank(outside) != outside_rank or rank(aug) != n-1:
        return None
    roots = basis(x for x in range(1 << big) if not combine(aug, x))
    dim = len(roots)
    assert dim == s+1
    tags = [column(roots, i) for i in range(big)]
    core_tags = tags[m:]
    zs = [rng.randrange(1 << big) for _ in range(m)]
    comps = [combine(aug, z) for z in zs]
    pairs = [p for p in combinations(range(m), 2) if rng.randrange(2)]
    ws = [w for w in combinations(range(2*s), s) if rng.randrange(2)]
    if not pairs or not ws:
        return None
    omitted = [tuple(b for b in range(2*s) if b not in w) for w in ws]
    cov = 0
    for i, j in pairs:
        for w in ws:
            physical = [(big+h, comps[h]) if h in (i, j) else (h, outside[h])
                        for h in range(m)] + [(m+b, core[b]) for b in w]
            cofs = cofactors([v for idx,v in physical])
            cov ^= sum(1 << idx for a, (idx,v) in enumerate(physical) if (cofs>>a)&1)
    def val(removed, *last):
        return core_response(omitted,core_tags,removed,last)
    for i in range(m):
        pred = 0
        for edge in pairs:
            if i not in edge:
                continue
            j, = [x for x in edge if x != i]
            z = zs[j]
            pred ^= ((z >> i)&1) * val((),tags[j])
            pred ^= ((z >> j)&1) * val((),tags[i])
            for b in range(2*s):
                pred ^= ((z>>(m+b))&1)*val((b,),tags[i],tags[j])
        assert ((cov>>(big+i))&1) == pred
    units = [1 << i for i in range(dim)]
    if any(val((),v) for v in units):
        return 'loud-0'
    if any(val((b,),u,v) for b in range(2*s) for u,v in combinations(units,2)):
        return 'loud-1'
    assert cov < (1 << big) and not combine(aug, cov)
    rootcoord, = [j for j in range(1 << dim) if combine(roots,j) == cov]
    for eta in range(1 << dim):
        pred = 0
        for i,j in pairs:
            for b,c in combinations(range(2*s),2):
                zi, zj = zs[i]>>m, zs[j]>>m
                cross = (((zi>>b) & (zj>>c)) ^ ((zi>>c) & (zj>>b))) & 1
                pred ^= cross * val((b,c),tags[i],tags[j],eta)
        assert pred == dot(eta,rootcoord)
    return 'quiet-active' if cov else 'quiet-zero'


def low_displacement(rng):
    # One typed outside, a two-direction physical core, and a two-root top.
    m = 10
    h = m-2
    counted = {}
    for _ in range(300):
        a = [rng.randrange(1 << h) for _ in range(m)]
        b = [rng.randrange(1 << h) for _ in range(m)]
        piv, roots = reducer(a)
        if len(roots) != 2:
            continue
        x = [roots]
        for _d in (1,2):
            x.append([solve(piv, combine(b,z)) ^ combine(roots,rng.randrange(4))
                      for z in x[-1]])
        if rank([z for pair in x for z in pair]) != 6:
            continue
        j0 = [rng.randrange(4) for _ in range(m)]
        j1 = [rng.randrange(4) for _ in range(m)]
        core = [rng.randrange(4) for _ in range(3)]
        bottom = [[combine(j0,x[d][i]) ^ (combine(j1,x[d-1][i]) if d else 0)
                   for i in range(2)] for d in range(3)]
        func = [[sum(rank([bottom[alpha-p][1-i],core[alpha]])==2
                     for alpha in range(p,3)) % 2 for p in range(3)] for i in range(2)]
        low = 0
        for d in range(3):
            for marked in combinations(range(m),d):
                mask = sum(1 << v for v in marked)
                cols = [b[v] | (j1[v]<<h) if v in marked else a[v] | (j0[v]<<h)
                        for v in range(m)] + [core[d]<<h]
                cofs = cofactors(cols)
                z = cofs & ((1<<m)-1)
                low ^= (z & ~mask) | ((z & mask)<<m) | ((cofs>>m)*core[d]<<(2*m))
        candidates = [v for v in range(4) if combine(roots,v) == (low & ((1<<m)-1))]
        member = bool(candidates) and not ((low >> m) & ((1<<m)-1))
        expect = not any(f[1] or f[2] for f in func)
        assert member == expect
        if member:
            coord = func[0][0] | (func[1][0]<<1)
            assert candidates == [coord]
            assert (low>>(2*m)) == combine(bottom[0],coord)
        label = 'nonmember' if not member else ('nonzero' if low else 'zero')
        counted[label] = counted.get(label,0)+1
    assert set(counted) == {'nonmember','nonzero','zero'}
    return counted


def packet_test():
    def decode(xs):
        return fuser([fuser(xs[i:i+3], (1,2)) for i in range(0,9,3)], (1,3))
    for center in (1,2,3):
        complement, = [v for v in (1,2,3) if not decode([v]+[center]*8)]
        assert complement != center
        for i in range(9):
            one = [center]*9
            one[i] = complement
            assert decode(one)==0
            for j in range(i):
                two = one.copy()
                two[j] = complement
                assert decode(two) in (0,center)


if __name__ == '__main__':
    rng = Random(33835)
    counts = {}
    for s,m in ((1,4),(2,4),(3,3)):
        for j in range(s-1,2*s+1):
            for _ in range(100):
                label = single_instance(rng,s,m,j)
                if label is not None:
                    counts[label] = counts.get(label,0)+1
    assert set(counts) == {'loud-0','loud-1','quiet-active','quiet-zero'}
    packet_test()
    print('direct determinant/core-kernel checks:', counts)
    print('typed low offset checks:', low_displacement(rng))
