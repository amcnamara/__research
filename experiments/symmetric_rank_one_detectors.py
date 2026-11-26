"""Check the binary norm fold, SCC decomposition and 15 real boundary detectors."""
from random import Random

from marked_rank_one_pins import dot, even, field, gf_rank, graph, rank


def indices(x):
    return [i for i in range(x.bit_length()) if x >> i & 1]


def diagonal(rows):
    return sum(row & (1 << i) for i, row in enumerate(rows))


def subdet(rows, mask):
    return int(rank(rows[i] & mask for i in indices(mask)) == mask.bit_count())


def update(rows, u, v):
    return [row ^ (v if u >> i & 1 else 0) for i, row in enumerate(rows)]


def components(rows):
    reachable = [row | (1 << i) for i, row in enumerate(rows)]
    for k in range(len(rows)):
        for i in range(len(rows)):
            if reachable[i] >> k & 1:
                reachable[i] |= reachable[k]
    parts = set()
    for i, row in enumerate(reachable):
        parts.add(sum(1 << j for j in indices(row) if reachable[j] >> i & 1))
    return sorted(parts)


def mutual(rows):
    return [sum(1 << j for j in indices(row) if rows[j] >> i & 1)
            for i, row in enumerate(rows)]


def binary_radical(rows, q, mask):
    return [x for x in range(1 << len(rows)) if not x & ~mask
            and not dot(q, x) and all(not dot(rows[i], x) for i in indices(mask))]


def probe(rows, q, p, linear):
    n = len(rows)
    if linear == 1:
        return rows[:]
    f, g, h, k = [(linear >> j) & 1 for j in range(4)]
    if not k:
        a = (q if g else 0) ^ (p if h else 0)
        return [row | ((a >> i & 1) << n) for i,row in enumerate(rows)] + [a | (f << n)]
    a, b, c = h, g, f ^ (g & h)
    border = [row | ((q >> i & 1) << n) | ((p >> i & 1) << (n+1))
              for i,row in enumerate(rows)]
    return border + [q | (a << n) | (c << (n+1)), p | (c << n) | (b << (n+1))]


def master_probe(rows,q,p):
    """Six controls encode all nonzero linear boundary signatures by pinning."""
    n = len(rows)
    extended = probe(rows,q,p,9)
    for loop, neighbors in [(1,1),(1,2),(1,3),(0,19)]:
        k = len(extended)
        neighbors <<= n
        for i in indices(neighbors):
            extended[i] |= 1 << k
        extended.append(neighbors | (loop << k))
    return extended


def master_controls(linear):
    f, g, h, k = [(linear >> j) & 1 for j in range(4)]
    if k:
        # Initial cross entry 1; the third helper also shifts both diagonals.
        cross = 1 ^ f ^ (g & h)
        return 3 | ((h ^ cross) << 2) | ((g ^ cross) << 3) | (cross << 4)
    if g and h:
        return 35 | (f << 2)
    if g:
        return 1 | (f << 2)
    if h:
        return 2 | (f << 3)
    return 0


def parity_lift(rows):
    m = diagonal(rows)
    n = len(rows)
    return [r | ((m >> i & 1) << n) for i,r in enumerate(update(rows,m,m))] + [m]


def chord_word(rows):
    """Complete insertion search for tiny validation instances."""
    def insert(word, k):
        if k == len(rows):
            return word
        need = rows[k] & ((1 << k)-1)
        for start in range(len(word)+1):
            active = 0
            for end in range(start, len(word)+1):
                if active == need:
                    child = word[:start] + [k] + word[start:end] + [k] + word[end:]
                    answer = insert(child, k+1)
                    if answer is not None:
                        return answer
                if end < len(word):
                    active ^= 1 << word[end]
        return None
    return insert([],0)


def detector(rows, word):
    """The directed intersections sign the alternating parity lift."""
    n = len(rows)
    ends = [(word.index(i), len(word)-1-word[::-1].index(i)) for i in range(n+1)]
    def sign(i,j):
        a,b = ends[i]
        c,d = ends[j]
        return int(a < c < b < d) - int(c < a < d < b)
    v = [sign(i,n) for i in range(n)]
    return [[sign(i,j) + v[i]*v[j] for j in range(n)] for i in range(n)]


def exact_det(matrix):
    matrix = [row[:] for row in matrix]
    den = sgn = 1
    for j in range(len(matrix)-1):
        k = next((i for i in range(j,len(matrix)) if matrix[i][j]), None)
        if k is None:
            return 0
        if k != j:
            matrix[j],matrix[k] = matrix[k],matrix[j]
            sgn = -sgn
        a = matrix[j][j]
        for i in range(j+1,len(matrix)):
            for k in range(j+1,len(matrix)):
                matrix[i][k], rem = divmod(a*matrix[i][k]-matrix[i][j]*matrix[j][k], den)
                assert not rem
        den = a
    return sgn*matrix[-1][-1] if matrix else 1


def detector_count(detectors, n, available):
    size = 1 << available.bit_count()
    transform = [size]
    for M in detectors:
        kept = indices(available) + list(range(n,len(M)))
        matrix = [[M[i][j] + int(i == j and i < n) for j in kept] for i in kept]
        transform.append(size - 2*exact_det(matrix))
    numerator = 4*sum(transform[:4])-sum(transform)
    assert numerator % 16 == 0
    return numerator//16


def fold_checks():
    rng = Random(902)
    tab = field(2)
    stats = [0]*6
    for n in range(1,8):
        for _ in range(48):
            S = graph(n,rng.randrange(1<<(n*(n-1)//2)))
            for i in range(n):
                S[i] ^= rng.randrange(2)<<i
            m,q,p = diagonal(S),rng.randrange(1<<n),rng.randrange(1<<n)
            D = update(S,m^q,q)
            H = mutual(D)
            parts = components(D)
            descent = all(not ((D[i]^H[i]) & part) for part in parts for i in indices(part))
            support_equal = True
            stats[0] += 1
            stats[1] += descent
            stats[2] += len(parts) > 1
            for X in range(1<<n):
                I = indices(X)
                C = [[(S[i] >> j & 1) ^ (2 if q >> i & q >> j & 1 else 0) for j in I] for i in I]
                U = [[v ^ (p >> i & p >> j & 1) for j,v in zip(I,row)] for i,row in zip(I,C)]
                assert subdet(D,X) == (gf_rank(C,tab)==len(I))
                assert subdet(update(D,p,p^q),X) == (gf_rank(U,tab)==len(I))
                support_equal &= subdet(D,X) == subdet(H,X)
                if descent:
                    assert binary_radical(S,q,X) == binary_radical(H,0,X)
                global_rad = set(binary_radical(S,q,X))
                local_rad = {0}
                for part in parts:
                    local_rad = {x | y for x in local_rad for y in binary_radical(S,q,X&part)}
                assert global_rad == local_rad
                stats[3] += 1
                stats[4] += descent
                stats[5] += (not subdet(D,X) and subdet(update(D,p,p^q),X))
            assert support_equal == descent
    return stats


def count_checks(S,q,p):
    n = len(S)
    detected = []
    readings = []
    for linear in range(1,16):
        B = probe(S,q,p,linear)
        word = chord_word(parity_lift(B))
        if word is None:
            return None
        M = detector(B,word)
        for X in range(1<<len(B)):
            I = indices(X)
            assert exact_det([[M[i][j] for j in I] for i in I]) == subdet(B,X)
        detected.append(M)
        readings.append([subdet(B,X | (((1<<len(B))-(1<<n)))) for X in range(1<<n)])
    master = master_probe(S,q,p)
    for l in range(1,16):
        controls = master_controls(l) << n
        assert [subdet(master,X | controls) for X in range(1<<n)] == readings[l-1]
    counts = []
    for X in range(1<<n):
        sig = sum(readings[(1<<j)-1][X] << j for j in range(4))
        assert all(readings[l-1][X] == dot(l,sig) for l in range(1,16))
        counts.append(int(sig & 3 == 0 and sig & 12 != 0))
    for X in range(1<<n):
        assert detector_count(detected,n,X) == sum(counts[Y] for Y in range(1<<n) if not Y & ~X)
    witness = any(even(S,x) and not dot(q,x) and dot(p,x) for x in range(1<<n))
    assert bool(sum(counts)) == witness
    return sum(counts)


if __name__ == '__main__':
    print('instances, symmetric descent, multiple SCCs, principal tests, symmetric radical tests, gains',
          fold_checks())
    S = [3,5,6]
    assert [count_checks(S,6,p) for p in (1,2,4,7)] == [None,1,1,1]
    S = [4,10,5,10]
    assert [count_checks(S,3,p) for p in (1,4)] == [1,0]
    assert [x for x in range(16) if even(S,x) and not dot(3,x)] == [0,11]
    rng = Random(3002)
    passed = rejected = gains = 0
    for n in range(1,6):
        for _ in range(24):
            S = graph(n,rng.randrange(1<<(n*(n-1)//2)))
            for i in range(n):
                S[i] ^= rng.randrange(2)<<i
            count = count_checks(S,rng.randrange(1<<n),rng.randrange(1<<n))
            if count is None:
                rejected += 1
            else:
                passed += 1
                gains += count
    print('random circle families, failed circle promises, total gaining principals', passed,rejected,gains)
    # Full-rank examples for the single-master detector test.
    for S,q,p in [([17,2,8,12,1],6,1), ([0,52,14,4,34,50],34,1), ([1,12,6,2],12,1)]:
        master = master_probe(S,q,p)
        word = chord_word(parity_lift(master))
        assert word is not None
        M = detector(master,word)
        n = len(S)
        probes = []
        for linear in range(1,16):
            I = list(range(n)) + [n+j for j in indices(master_controls(linear))]
            probes.append([[M[i][j] for j in I] for i in I])
        D = update(S,diagonal(S)^q,q)
        E = update(D,p,p^q)
        expected = sum(1 for X in range(1<<n) if not subdet(D,X) and subdet(E,X))
        assert detector_count(probes,n,(1<<n)-1) == expected
