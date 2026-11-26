"""Compare pinned folded determinants and XOR-group-algebra Pfaffians to direct subsets."""

from functools import lru_cache
from itertools import combinations, product
from random import Random

from quaternary_binary_line import terminal_pair, wedge
from quaternary_descent import augment
from terminal_pfaffian_minors import bits, det2, mul, pfaffian


def xor(values):
    result = 0
    for x in values:
        result ^= x
    return result


# Two packed bits per group coefficient, on as many XOR bins as the operands use.
@lru_cache(maxsize=32768)
def convolution(x, y):
    if x == 0 or y == 0:
        return 0
    if x == 1 or y == 1:
        return x*y
    value = 0
    for i in range((x.bit_length()+1)//2):
        a = (x >> (2*i)) & 3
        if a:
            for j in range((y.bit_length()+1)//2):
                b = (y >> (2*j)) & 3
                value ^= mul(a,b) << (2*(i ^ j))
    return value


def times(a, b):
    k = len(a)
    result = [0]*k
    for i,x in enumerate(a):
        if x:
            for j in range(k-i):
                if b[j]:
                    result[i+j] ^= convolution(x,b[j])
    return result


def inverse_unit(p):
    assert p[0] == 1
    inverse = [1]
    for i in range(1,len(p)):
        inverse.append(xor(convolution(p[j],inverse[i-j]) for j in range(1,i+1)))
    return inverse


def truncated_pf(matrix):
    n = len(matrix)
    if n % 2:
        return 0
    h = n//2
    if h == 0:
        return 1
    entries = [[[int((i ^ 1) == j),x]+[0]*(h-1) for j,x in enumerate(row)]
               for i,row in enumerate(matrix)]
    answer = [1]+[0]*h
    for i in range(0,n,2):
        pivot = entries[i][i+1]
        inv = inverse_unit(pivot)
        answer = times(answer,pivot)
        for j in range(i+2,n):
            a,b = times(entries[i][j],inv),times(entries[i+1][j],inv)
            for k in range(j+1,n):
                c,d = times(a,entries[i+1][k]),times(b,entries[i][k])
                entries[j][k] = [val ^ x ^ y for val,x,y in zip(entries[j][k],c,d)]
    return answer[h]


def direct_ring_pf(matrix):
    @lru_cache(None)
    def expand(mask):
        if mask == 0:
            return 1
        i = (mask & -mask).bit_length()-1
        rest = mask ^ (1 << i)
        return xor(convolution(matrix[i][j],expand(rest ^ (1 << j))) for j in bits(rest))
    return expand((1 << len(matrix))-1)


def block_norm(matrix, hashes, force, omit):
    n = len(matrix)
    doubled = [[0]*(2*n) for _ in range(2*n)]
    for i in range(n):
        doubled[i][i+n] = doubled[i+n][i] = int(not (force >> i & 1))
        for j in range(i+1,n):
            x = matrix[i][j]
            y = x << (2*(hashes[i] ^ hashes[j])) if not (omit & ((1<<i)|(1<<j))) else 0
            doubled[i][j] = doubled[j][i] = y
            doubled[i+n][j+n] = doubled[j+n][i+n] = mul(x,x)
    return truncated_pf(doubled)


def pencil_matrices(base, u, v):
    delta = wedge(u,v)
    return [[[x ^ mul(t,y) for x,y in zip(row,drow)] for row,drow in zip(base,delta)]
            for t in range(4)] + [augment(base,u,v)]


def direct_directions(mats, n, apex):
    pf = list(map(pfaffian,mats))
    result = []
    for s in range(1 << n):
        extra = (int(apex) * (s.bit_count() % 2)) << n
        even = s | extra
        binary = [int(bool(p(even))) for p in pf[:4]]
        binary.append(int(bool(pf[4](even | (3 << (n+int(apex)))))))
        assert sum(binary) in (0,4)
        result.append(binary)
    return result


def folded_binary(mats, labels, t):
    n = len(labels)
    f = [label & 1 for label in labels]
    g = [label >> 1 & 1 for label in labels]
    h = [label >> 2 & 1 for label in labels]
    a,b = t & 1,t >> 1
    u = [gi ^ ((a ^ b) & fi) for gi,fi in zip(g,f)]
    v = [hi ^ (b & fi) for hi,fi in zip(h,f)]
    return [[(mats[t][i][j] & 1) ^ (u[i] & u[j]) ^ (u[i] & v[j]) ^ (v[i] & v[j])
             for j in range(n)] for i in range(n)]


def check_pins(graph, labels):
    base,_ = terminal_pair(graph,labels)
    n = len(labels)
    mats = pencil_matrices(base,[x & 1 for x in labels]+[1],[x >> 1 for x in labels]+[1])
    rows = direct_directions(mats,n,True)
    counts = [sum(row.count(0) == 1 and not row[t] for row in rows) for t in range(5)]
    total = 0
    for t in (0,2,3):
        d = folded_binary(mats,labels,t)
        for pin in product((-1,0,1),repeat=n):
            forced = sum(1 << i for i,x in enumerate(pin) if x == 1)
            free = [i for i,x in enumerate(pin) if x == -1]
            evaluations = []
            for val in range(1 << len(free)):
                on = {free[j] for j in bits(val)}
                # D column for required pins, unit for a zero pin, unit+x_j*D otherwise.
                eval_matrix = [[(int(i==j) & (pin[j]!=1)) ^ (x & (pin[j]==1 or j in on))
                                for j,x in enumerate(line)] for i,line in enumerate(d)]
                evaluations.append(det2(eval_matrix,(1 << n)-1))
            # Recover every multilinear coefficient independently from these evaluations.
            for j in range(len(free)):
                for mask in range(len(evaluations)):
                    if mask >> j & 1:
                        evaluations[mask] ^= evaluations[mask ^ (1 << j)]
            for subset,value in enumerate(evaluations):
                mask = forced | sum(1 << free[j] for j in bits(subset))
                assert value == rows[mask][t]
                total += 1
    return total,counts


def check_buckets(mats,n,apex,hashes,b,force,omit):
    rows = direct_directions(mats,n,apex)
    expected = [0]*5
    pairs = {(t,u):0 for t,u in combinations(range(5),2)}
    for mask,row in enumerate(rows):
        if (mask & force) != force or (mask & omit):
            continue
        unit = 1 << (2*xor(hashes[i] for i in bits(mask)))
        for t,x in enumerate(row):
            if x:
                expected[t] ^= unit
        if row.count(0) == 1:
            direction = row.index(0)
            for pair in pairs:
                if direction in pair:
                    pairs[pair] ^= unit
    actual = []
    for t,mat in enumerate(mats):
        inf = (3 << (n+int(apex))) if t == 4 else 0
        ports = hashes+[0]*(len(mat)-n)
        val = block_norm(mat,ports,force | inf,omit)
        assert val == expected[t]
        if t == 4:
            # Cross-check the alternative four deletions extracting both infinity ports.
            extra = n+int(apex)
            four = [block_norm(mat,ports,force,omit | (x << extra)) for x in range(4)]
            assert xor(four) == val
        actual.append(val)
    for (t,u),value in pairs.items():
        assert actual[t] ^ actual[u] == value
    return len(pairs)*(1 << b)


def check_spectator(graph, labels, anchor, rng):
    n = len(graph)
    side = 4
    combined = [row+[0]*side for row in graph]+[[0]*(n+side) for _ in range(side)]
    for i,j in combinations(range(n,n+side),2):
        combined[i][j] = combined[j][i] = rng.randrange(2)
    for i in range(n,n+side):
        combined[anchor][i] = combined[i][anchor] = rng.randrange(2)
    def responses(a, lab):
        base,_ = terminal_pair(a,lab)
        u,v = [x & 1 for x in lab]+[1],[x >> 1 for x in lab]+[1]
        return direct_directions(pencil_matrices(base,u,v),len(lab),True)
    small = responses(graph,labels)
    extended = responses(combined,labels+[0]*side)
    side_pf = pfaffian([row[n:] for row in combined[n:]])
    for mask,row in enumerate(extended):
        old, fresh = mask % (1 << n), mask >> n
        if fresh.bit_count() % 2:
            factor = ((old >> anchor) & 1) * xor(
                combined[anchor][i+n] * side_pf(fresh ^ (1 << i)) for i in bits(fresh))
            old &= ~(1 << anchor)
        else:
            factor = side_pf(fresh)
        assert row == [factor*x for x in small[old]]
    return len(extended)


def main():
    rng = Random(18612)
    raw = 0
    for n in range(9):
        for b in range(3):
            ring = 1 << (2*(1 << b))
            mat = [[0]*n for _ in range(n)]
            for i,j in combinations(range(n),2):
                mat[i][j] = mat[j][i] = rng.randrange(ring)
            assert truncated_pf(mat) == direct_ring_pf(mat)
            raw += 1
    triangle = [[int(i!=j) for j in range(3)] for i in range(3)]
    star = [row.copy() for row in triangle]
    star[1][2] = star[2][1] = 0
    pins = buckets = cases = spectators = 0
    for g,w in [(triangle,[1,3,0,2,2]),(star,[0,2,0,4,2])]:
        amt, count = check_pins(g,[2,5,6])
        assert count == w
        pins += amt
        for anchor in range(3):
            spectators += check_spectator(g,[2,5,6],anchor,rng)
    for trial in range(12):
        apex = (trial % 2 == 0)
        n = 2+(trial % 3)
        if apex:
            graph = [[0]*n for _ in range(n)]
            for i,j in combinations(range(n),2):
                graph[i][j] = graph[j][i] = rng.randrange(2)
            labels = [rng.randrange(8) for _ in range(n)]
            pins += check_pins(graph,labels)[0]
            base,_ = terminal_pair(graph,labels)
            u,v = [x & 1 for x in labels]+[1],[x >> 1 for x in labels]+[1]
        else:
            base = [[0]*n for _ in range(n)]
            for i,j in combinations(range(n),2):
                base[i][j] = base[j][i] = rng.randrange(4)
            u,v = ([rng.randrange(4) for _ in range(n)] for _ in range(2))
        mats = pencil_matrices(base,u,v)
        b = trial % 3
        hashes = [rng.randrange(1 << b) for _ in range(n)]
        force, omit = rng.randrange(1 << n),rng.randrange(1 << n)
        omit &= ~force
        for required,absent in [(0,0),(force,omit),(1,0)]:
            buckets += check_buckets(mats,n,apex,hashes,b,required,absent)
            cases += 1
    print('group-algebra Pfaffians against direct matching expansion:',raw)
    print('pinned multilinear coefficients:',pins)
    print('both (2,5,6) population vectors verified')
    print('spectator ordinary masks, five responses per mask:',spectators)
    print('all-direction pinned pencil cases, pair-bucket bits:',cases,buckets)


if __name__ == '__main__':
    main()
