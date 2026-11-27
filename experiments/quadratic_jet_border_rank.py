"""Small exact tests for the quadratic-jet border and completion theorem."""
from itertools import combinations,product
from random import Random
from first_jet_density import rank
from low_degree_invertible_matrices import column_map, invert, mul


def submatrix(rows,I,J):
    return [sum(((rows[i] >> j) & 1) << a for a,i in enumerate(I)) for j in J]


def graphs():
    total = 0
    for n in range(1,6):
        pairs = list(combinations(range(n),2))
        for edges in range(1 << len(pairs)):
            rows = [0]*n
            for h,(a,b) in enumerate(pairs):
                if (edges >> h) & 1:
                    rows[a] |= 1 << b
                    rows[b] |= 1 << a
            cuts = []
            for inside in range(1 << n):
                I = [a for a in range(n) if (inside >> a) & 1]
                J = [a for a in range(n) if not (inside >> a) & 1]
                cuts.append(rank(submatrix(rows,I,J)))
            kappa = max(cuts)
            I,J = [],[]
            while True:
                fresh = sorted(set(range(n)).difference(I,J))
                added = next(((a,b) for a,b in product(fresh,repeat=2) if a != b
                              and invert(submatrix(rows,I+[a],J+[b])) is not None),None)
                if added is None:
                    break
                I.append(added[0]); J.append(added[1])
            inv = invert(submatrix(rows,I,J))
            for a in fresh:
                col = submatrix(rows,I,[a])[0]
                probe = column_map(inv,col)
                diag = (sum(((rows[a] >> j) & 1) << z for z,j in enumerate(J)) & probe).bit_count() % 2
                rows[a] |= diag << a
            assert len(I) <= kappa <= rank(rows) <= 3*len(I)
            total += 1
    return total


def times(a,b):
    ab = (a if b & 1 else 0) ^ ((a << 1) if b & 2 else 0)
    return ab if ab < 4 else ab ^ 7


def product_sum(xs,ys):
    a = 0
    for x,y in zip(xs,ys):
        a ^= times(x,y)
    return a


def moments():
    rng = Random(37)
    count = 0
    for m in range(3,10):
        weights = [1,2,3]+[1,1]*((m-3)//2) if m%2 else [1,1,2,2]+[1,1]*((m-4)//2)
        for c in ([weights] if m%2 else [weights,[1]*m]):
            gram = lambda p,q: product_sum(c,[times(x,y) for x,y in zip(p,q)])
            frame = []
            for j in range(m-2):
                x = [0]*m
                x[j] = 1
                x[-1] = times(c[j],times(c[-1],c[-1]))
                frame.append(x)
                assert product_sum(x,c) == 0
            # Hyperplane basis modulo all ones (chosen penultimate coordinate zero).
            mat = [[gram(x,y) for y in frame] for x in frame]
            assert any(mat[i][i] for i in range(m-2)) == (len(set(c)) > 1)
            for i in range(len(mat)):
                p = next(j for j in range(i,len(mat)) if mat[j][i])
                mat[p],mat[i] = mat[i],mat[p]
                a = times(mat[i][i],mat[i][i])
                mat[i] = [times(a,y) for y in mat[i]]
                for j in range(i+1,len(mat)):
                    z = mat[j][i]
                    mat[j] = [x ^ times(z,y) for x,y in zip(mat[j],mat[i])]
            for _ in range(25):
                coeff = [rng.randrange(4) for x in frame]
                x = [product_sum(coeff, arr) for arr in zip(*frame)]
                assert product_sum(x,c) == 0
                count += 1
    return count


def minor_checks():
    rng = Random(82)
    count = 0
    for n in range(2,8):
        for _ in range(18):
            while True:
                top = [rng.randrange(1 << n) for i in range(n)]
                inv = invert(top)
                if inv is not None:
                    break
            bot = [rng.randrange(1 << n) for i in range(n)]
            matrix = mul(bot,inv)
            for i,j in combinations(range(n),2):
                for k,l in combinations(range(n),2):
                    cols = [(x & ~((1<<i)|(1<<j))) | (((y>>k)&1)<<i) | (((y>>l)&1)<<j)
                            for x,y in zip(top,bot)]
                    value = (((matrix[i]>>k)&1)*((matrix[j]>>l)&1) ^ ((matrix[i]>>l)&1)*((matrix[j]>>k)&1))
                    assert (rank(cols) == n) == value
                    count += 1
    return count


if __name__ == '__main__':
    print(f'{graphs()} all-graph cut/completion tests, {moments()} quaternary moment frames and '
          f'{minor_checks()} physical/ambient minor comparisons passed')
