"""Check reciprocal Pfaffian projections, binary bank hulls, and coupled extraction."""
from itertools import combinations, product
from random import Random

from coherent_periods_of_rank_three_private_pencils import fourier, rank
from listing_live_walsh_modes_of_a_signed_pfaffian import ADD, INV, MUL, NEG, pfaffian


def row_basis(vectors):
    pivots = {}
    for vector in vectors:
        value = vector
        while value:
            pos = value.bit_length()-1
            if pos not in pivots:
                pivots[pos] = value
                break
            value ^= pivots[pos]
    return list(pivots.values())


def dot(x,y):
    return (x & y).bit_count() % 2


def nullspace(rows,n):
    reduced = {}
    for row in rows:
        for k in sorted(reduced):
            if row >> k & 1:
                row ^= reduced[k]
        if row:
            k = (row & -row).bit_length()-1
            for j in reduced:
                if reduced[j] >> k & 1:
                    reduced[j] ^= row
            reduced[k] = row
    return [(1 << j) | sum(((row >> j) & 1) << k for k,row in reduced.items())
            for j in range(n) if j not in reduced]


def hull_from_symbolic(evaluate,n,rng):
    def extract(test):
        def nonempty(prefix):
            for _ in range(15):
                point = prefix+tuple(rng.randrange(1,9) for _ in range(n-len(prefix)))
                if test(point):
                    return True
            return False
        if not nonempty(()):
            return None
        prefix = ()
        for _ in range(n):
            prefix += (1 if nonempty(prefix+(1,)) else 2,)
        return sum((value == 2) << i for i,value in enumerate(prefix)) if test(prefix) else None
    base = extract(evaluate)
    if base is None:
        return None
    directions = []
    while True:
        for a in nullspace(directions,n):
            def violating(point):
                reciprocal = tuple(INV[value] if a >> i & 1 else value for i,value in enumerate(point))
                factor = 1
                for i,value in enumerate(point):
                    if a >> i & 1:
                        factor = MUL[factor][value]
                if not dot(a,base):
                    factor = NEG[factor]
                return ADD[evaluate(point)][MUL[factor][evaluate(reciprocal)]]
            y = extract(violating)
            if y is not None:
                directions.append(base^y)
                break
        else:
            return base,directions


def symbolic_test():
    rng = Random(1906)
    count = 0
    for n in range(2,7):
        for case in range(5):
            # One marked edge per bit in an actual skew matching matrix.
            size = 2*n
            coeff = {(i,j):rng.randrange(3) for i in range(size) for j in range(i+1,size)}
            def evaluate(values):
                a = [[0]*size for _ in range(size)]
                for (i,j),w in coeff.items():
                    if i % 2 == 0 and j == i+1:
                        w = MUL[w][values[i//2]]
                    a[i][j],a[j][i] = w,NEG[w]
                return pfaffian(a)
            support = [w for w in range(1 << n) if evaluate(tuple(2 if w >> i & 1 else 1 for i in range(n)))]
            got = hull_from_symbolic(evaluate,n,rng)
            if support:
                base,directions = got
                assert base in support
                assert rank(directions) == rank([w^base for w in support])
                assert rank(directions+[w^base for w in support]) == len(directions)
            else:
                assert got is None
            count += 1
    return count


def membership(j, selected):
    return rank([row & selected for i,row in enumerate(j) if selected >> i & 1]) == selected.bit_count()


def radius_two_hull(j):
    n = len(j)
    directions = [1 << i for i in range(n) if (j[i] >> i) & 1]
    directions += [(1 << i) ^ (1 << k) for i,k in combinations(range(n),2)
                   if membership(j, (1 << i) ^ (1 << k))]
    return row_basis(directions)


def matrix_controls():
    count = 0
    for n in range(1,5):
        upper = [(i,j) for i in range(n) for j in range(i,n)]
        for entries in range(1 << len(upper)):
            j = [0]*n
            for k,(v,w) in enumerate(upper):
                if entries >> k & 1:
                    j[v] |= 1 << w
                    j[w] |= 1 << v
            all_words = [w for w in range(1 << n) if membership(j,w)]
            directions = radius_two_hull(j)
            assert rank(all_words) == len(directions) == rank(all_words+directions)
            count += 1
    return count


def displayed_bank(j,anchor,rng):
    n = len(j)
    b = [((anchor >> i) & 1) << i | (1 << (n+i)) for i in range(n)]
    b += [(1 << i) | ((row ^ (1 << i)) << n) for i,row in enumerate(j)]
    u = [1 << i for i in range(n)]
    for _ in range(8*n):
        i,k = rng.sample(range(2*n),2)
        b[i] ^= b[k]
        for l in range(2*n):
            b[l] ^= ((b[l] >> k) & 1) << i
        u = [v ^ (((v >> k) & 1) << i) for v in u]
    return b,u


def toggle(rows,v):
    return [row ^ (v if v >> i & 1 else 0) for i,row in enumerate(rows)]


def infer_bank(b,u):
    size = len(b)
    anchor = 0
    while rank(b) < size:
        i = next(i for i,v in enumerate(u) if rank(b+[v]) > rank(b))
        b = toggle(b,u[i])
        anchor ^= 1 << i
    directions = []
    for i,v in enumerate(u):
        first = toggle(b,v)
        if rank(first) == size:
            directions.append(1 << i)
        for k in range(i):
            if rank(toggle(first,u[k])) == size:
                directions.append((1 << i) | (1 << k))
    return anchor,directions


def dense_bank_control():
    rng = Random(867)
    n = 14
    planted = rng.randrange(1 << n)
    banks, equations = [], []
    for omitted in range(n):
        hosts = [v for v in range(n) if v != omitted]
        rng.shuffle(hosts)
        d = len(hosts)//2
        upper, lower = hosts[:d],hosts[d:]
        j = [0]*n
        j[omitted] = 1 << omitted
        for i,v in enumerate(upper):
            for k,w in enumerate(lower):
                if i == 0 or k == 0 or rng.randrange(2):
                    j[v] |= 1 << w
                    j[w] |= 1 << v
        exchange = next(z for z in (rng.randrange(1 << n) for _ in range(10000))
                        if z.bit_count() >= 4 and membership(j,z))
        anchor = planted ^ exchange
        shown,u = displayed_bank(j,anchor,rng)
        discovered,directions = infer_bank(shown,u)
        assert membership(j,discovered ^ anchor)
        [normal] = nullspace(directions,n)
        assert normal == ((1 << n)-1) ^ (1 << omitted)
        equations.append((normal,dot(normal,discovered)))
        banks.append((j,anchor))
    solutions = [w for w in range(1 << n) if all(dot(a,w) == b for a,b in equations)]
    assert solutions == [planted] and all(membership(j,planted^anchor) for j,anchor in banks)
    assert not any(anchor == planted for _,anchor in banks)
    return n,planted


def coherent_labels():
    # For a general field score, sample the binary Fourier transform of its three labels.
    rng = Random(404)
    count = 0
    for n in range(1,6):
        for _ in range(8):
            f = [rng.randrange(3) for _ in range(1 << n)]
            modes = [x for x,c in enumerate(fourier(f)) if c % 3]
            target = row_basis([x | (1 << n) for x in modes])
            full = f+[(-v) % 3 for v in f]
            mass = [0]*len(full)
            for label in range(3):
                coeff = fourier([int(v == label) for v in full])
                mass = [a+b*b for a,b in zip(mass,coeff)]
            samples = [j for j,v in enumerate(mass) if v]
            assert rank(target) == rank(samples) == rank(target+samples)
            for shift in range(len(full)):
                delta = sum(v != full[i^shift] for i,v in enumerate(full))
                assert sum(w for z,w in enumerate(mass) if dot(z,shift))*2 == delta*len(full)
            count += 1
    return count


if __name__ == '__main__':
    print(f'{symbolic_test()} paired-port Pfaffians, {coherent_labels()} coherent label distributions.')
    print(f'{matrix_controls()} binary symmetric supports and their full radius-two spans.')
    print('Dense nonlinear banks recovered:', dense_bank_control())
