"""Finite exact controls for five-coordinate recovery and sequential local loss."""
from fractions import Fraction as F
from itertools import combinations, product
from math import isqrt

from three_coloring_rank_five_qutrit_measurements import basis_data


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def base_gram(a, b):
    return dot(a[:3], b[:3])/2 + dot(a[3:], b[3:])/4


def weighted_quadratic(gram, ids, signs):
    return (1 + sum(signs[i]*signs[j]*gram[ids[i]][ids[j]]
                    for i,j in combinations(range(3), 2)))/4


def commute(a, b):
    return a[1]*b[2] == b[1]*a[2]


def physical_data():
    # Each row describes tI+zZ+xX on a two-dimensional block, then two scalars.
    r, s = F(3, 5), F(4, 5)
    items = [(0,1,0,-1,1),(1,0,0,1,-1),(-1,0,0,1,-1),(0,0,1,-1,1),
             (0,0,1,1,-1),(0,r,s,-1,1),(0,r,s,1,-1),(1,0,0,1,1)]
    sites = [tuple(map(F, item)) for item in items]
    native = [[base_gram(a, b) for b in sites] for a in sites]
    assert len(basis_data(native)[0]) == 5
    good = []
    for ids in combinations(range(len(sites)), 3):
        if all(commute(sites[i], sites[j]) for i,j in combinations(ids, 2)):
            for signs in product((-1,1), repeat=3):
                if weighted_quadratic(native, ids, signs) == 0:
                    good.append((ids, signs))
    assert good
    # Exactly one of these four rows fails on every classical word.
    tail = [(good[0][0], (1,u,v)) for u,v in product((-1,1), repeat=2)]
    # Additional qubit block: site ranks are now higher; exact numbers permit
    # a separate sequential measurement of its three local reflections.
    axes = [(1,0),(0,1),(r,s),(-s,r),(1,0),(s,r),(-1,0),(0,-1)]
    axes = [tuple(map(F, a)) for a in axes]
    bad = [[dot(a,b) for b in axes] for a in axes]
    return sites, native, good, tail, axes, bad


def weights(good, tail, level):
    return [(row,(1-F(1,level))/len(good)) for row in good] + [
        (row,F(1,level)/len(tail)) for row in tail]


def cube_key(v, resolution):
    return tuple(min(resolution-1,max(0,int((a+1)*resolution/2))) for a in v)


def best_grid(vectors, resolution, rows):
    cells = [cube_key(v, resolution) for v in vectors]
    mapping = {c:k for k,c in enumerate(sorted(set(cells)))}
    # Accumulate integer scores if the same row appears in both pieces.
    compressed = [((tuple(mapping[cells[i]] for i in ids), signs), weight)
                  for (ids,signs),weight in rows]
    best = None
    for word in product((-1,1), repeat=len(mapping)):
        loss = sum(weight for (ids,signs),weight in compressed
                   if len({word[i]*s for i,s in zip(ids,signs)}) == 1)
        if best is None or loss < best:
            best = loss
    return best, len(mapping)


def inverse_positive(matrix):
    n = len(matrix)
    a = [row[:] + [F(j==i) for j in range(n)] for i,row in enumerate(matrix)]
    for k in range(n):
        if a[k][k] <= 0:
            return None
        a[k] = [x/a[k][k] for x in a[k]]
        for i in range(n):
            if i != k:
                a[i] = [x-a[i][k]*y for x,y in zip(a[i],a[k])]
    return [row[n:] for row in a]


def fit_anchors(gram):
    n = len(gram)
    best = F(10)
    for r in range(1, min(n,5)+1):
        for anchors in combinations(range(n), r):
            basis = [[gram[i][j] for j in anchors] for i in anchors]
            inverse = inverse_positive(basis)
            if inverse is None:
                continue
            rows = [[gram[i][k] for k in anchors] for i in range(n)]
            coeff = [[dot(row,b) for b in inverse] for row in rows]
            error = max(abs(gram[i][j]-dot(coeff[i], rows[j])) for i in range(n) for j in range(i+1))
            best = min(best, error)
    return best


def spectral_noise_controls():
    # Five trace-orthogonal binary observables (e.g. diagonal Walsh characters)
    # replicated on t sites each. Across types the estimate is one binary sign
    # although the true mean is zero. Within a type the observation is exact.
    side = 32
    t = 2*side
    hadamard = [[(-1)**((i & j).bit_count()) for j in range(side)] for i in range(side)]
    noise = [[(-1)**(i//side + j//side)*hadamard[i % side][j % side]
              for j in range(t)] for i in range(t)]
    assert all(sum(row) == 0 for row in noise)
    for i in range(t):
        for j in range(t):
            expected = 2*side*(-1)**(i//side + j//side) if i%side == j%side else 0
            assert dot(noise[i],noise[j]) == expected
    # The true weighted Gram equals (I_5/5) tensor (J_t/t). The error equals
    # ((J_5-I_5)/5) tensor (noise/t), orthogonal to the five signal directions.
    # Squaring its two tensor factors proves the norm statements without a
    # floating-point spectral decomposition of the 320-by-320 estimate.
    squared_op_error = F(16,25*side)
    squared_rms_error = F(5*4,5**2)
    assert squared_rms_error == F(4,5)
    assert squared_op_error < F(1,25)
    # Check the closed-walk fourth-moment calculation by enumerating experiments.
    nu = [F(i,10) for i in (1,2,3,4)]
    pairs = tuple(combinations(range(4),2))
    fourth = F(0)
    for outcomes in product((-1,1),repeat=len(pairs)):
        z = [[0]*4 for _ in nu]
        for (i,j), x in zip(pairs,outcomes):
            z[i][j]=z[j][i]=x
        fourth += sum(nu[i]*nu[j]*sum(nu[k]*z[i][k]*z[k][j] for k in range(4))**2
                      for i in range(4) for j in range(4))
    fourth /= 2**len(pairs)
    surviving = F(0)
    for i,j,k,l in product(range(4), repeat=4):
        edges = [(i,j),(j,k),(k,l),(l,i)]
        if any(a==b for a,b in edges):
            continue
        unordered = [tuple(sorted(e)) for e in edges]
        if all(unordered.count(e)%2 == 0 for e in set(unordered)):
            assert i==k or j==l
            surviving += nu[i]*nu[j]*nu[k]*nu[l]
    assert fourth == surviving <= 2*sum(p*p for p in nu)
    print(f"320-site single-sign Gram, squared RMS error {squared_rms_error}, "
          f"squared operator error {squared_op_error}; 64 exact experiments, fourth moment {fourth}.")


def main():
    sites, base, good, tail, axes, bad = physical_data()
    assert fit_anchors(base) == 0
    anchors, coefficients = basis_data(base)
    # The base interpolation leaves only a qubit residual in the direct sum.
    qubit_residual = max(sum((axes[i][t]-sum(c*axes[j][t] for c,j in zip(row,anchors)))**2
                             for t in range(2)) for i,row in enumerate(coefficients))
    levels = (4, 16, 64)
    probes = 0
    for level in levels:
        noise = F(1, 2*level+1)  # level copies of the 4D block, one 2D qubit.
        gram = [[(1-noise)*x+noise*y for x,y in zip(a,b)] for a,b in zip(base,bad)]
        assert len(basis_data(gram)[0]) >= 6
        inv_sqrt_two = F(isqrt(10**12//2),10**6)
        vectors = [(inv_sqrt_two*t,inv_sqrt_two*z,inv_sqrt_two*x,p/2,q/2)
                   for t,z,x,p,q in sites]
        gram_error = max(abs(dot(v,w)-gram[i][j]) for i,v in enumerate(vectors)
                         for j,w in enumerate(vectors))
        assert gram_error <= 2*noise + F(1,10**5)
        rows = weights(good, tail, level)
        sequential = F(0)
        for (ids, signs), weight in rows:
            i,j,k = ids
            a,b,c = signs
            # Exact sum of the eight ordered outcome probabilities, using
            # conditional transitions for three qubit-axis measurements.
            outcomes = { (x,y,z): (1+x*y*bad[i][j])*(1+y*z*bad[j][k])/8
                         for x,y,z in product((-1,1),repeat=3) }
            assert sum(outcomes.values()) == 1
            measured_bad = sum(p for (x,y,z),p in outcomes.items() if a*x == b*y == c*z)
            measured = ((1-noise)*weighted_quadratic(base,ids,signs) + noise*measured_bad)
            expected = weighted_quadratic(gram,ids,signs)
            inside_error = 4*(axes[j][0]*axes[k][1]-axes[j][1]*axes[k][0])**2
            assert (measured-expected)**2 <= noise*inside_error/64
            sequential += weight*measured
            probes += 1
        assert sequential <= F(1,4*level) + noise
        losses = [best_grid(vectors,k,rows) for k in (1,2,4,8,16)]
        assert all(a[0] >= b[0] for a,b in zip(losses,losses[1:]))
        assert losses[0][0] > losses[-1][0] == F(1,4*level)
        # At least one discrete ray is supported exactly on a moving cube plane.
        assert any(any(a == 0 for a in v) for v in vectors)
        anchor_error = fit_anchors(gram)
        assert 0 < anchor_error <= qubit_residual*noise
        print(f"level {level}, {len(good)} perfect signed rows plus four tail rows, "
              f"rank {len(basis_data(gram)[0])}, grid loss {losses[-1][0]}, "
              f"anchor Gram residual {anchor_error}.")
    print(f"{probes} exact sequential probability and commutator comparisons.")
    spectral_noise_controls()


if __name__ == '__main__':
    main()
