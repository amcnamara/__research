"""Exact signed-edge switching, finite candidate lists and quantum Fourier-sector controls."""

from itertools import product
from random import Random

from projecting_native_parity_errors import affine, reducer, xor_columns


def parity(x):
    return x.bit_count() % 2


def completions(q, subspace, planted, residuals):
    cols = [sum(((u >> j)&1) << i for i,u in enumerate(subspace)) for j in range(q)]
    rhs = sum(parity(u & planted) << i for i,u in enumerate(subspace))
    base, null = affine(cols, rhs)
    forms = {sum(parity(g & r) << j for j,g in enumerate(null)) for r in residuals}
    forms.discard(0)
    width = len(forms).bit_length()
    columns = []
    for j in range(len(null)):
        forbidden = {xor_columns(columns,x ^ (1 << j)) for x in forms if x.bit_length() == j+1}
        columns.append(next(z for z in range(1 << width) if z not in forbidden))
    for s in range(1 << width):
        yield base ^ xor_columns(null,sum(parity(s & col) << j for j,col in enumerate(columns)))


def switching():
    rng = Random(419)
    checked = 0
    for _ in range(80):
        q = rng.randrange(2,9)
        h = [rng.randrange(1 << q) for _ in range(7)]
        edges = []
        for _ in range(25):
            u,v = rng.sample(range(len(h)),2)
            c = rng.randrange(q)
            edges.append((u,v,c,(1 << c)^h[u]^h[v]))
        w,bits = rng.randrange(1 << q),rng.randrange(1 << len(h))
        chosen = [r for _,_,_,r in rng.sample(edges,3)]
        _,reduce = reducer(chosen)
        inside = [reduce(r)[0] == 0 for _,_,_,r in edges]
        initial = [(-1)**rng.randrange(2) for _ in edges]
        signs = [edge_sign*(-1)**(((w >> c)^(bits >> u)^(bits >> v))&1)
                 for (u,v,c,_),edge_sign in zip(edges,initial)]
        balance = [0]*len(edges)
        masks = list(completions(q,chosen,w,[e[3] for e in edges]))
        assert len(masks) < 2*(len(edges)+1)
        for a in masks:
            gauge = [parity((a^w)&x)^((bits >> j)&1) for j,x in enumerate(h)]
            for i,((u,v,c,r),s) in enumerate(zip(edges,signs)):
                measured = s*(-1)**(((a >> c)&1)^gauge[u]^gauge[v])
                assert measured == initial[i]*(-1)**parity((a^w)&r)
                balance[i] += measured
                checked += 1
        assert balance == [s*len(masks) if active else 0 for s,active in zip(initial,inside)]
    return checked


def dense():
    p = 31
    h = [1 << j for j in range(p)] + [0]*p
    residuals = []
    counts = [0]*(2*p)
    for j,k in product(range(p),repeat=2):
        color = j if 2*k < p or j == 0 else p+(j+k)%p
        counts[color] += 1
        residuals.append((1 << color)^h[j]^h[p+k])
    rank, _ = reducer(residuals)
    assert max(counts) <= p and rank >= p//2
    return residuals.count(0),len(residuals),rank


def cyclic_fourier():
    # At p=5, the squared magnitudes use only Q(sqrt(5)).
    p = 5
    words = list(product((-1,1),repeat=p))
    for b in words:
        objective = max(sum(abs(sum(a[j]*b[(k-j)%p] for j in range(p))) for k in range(p))
                        for a in words)
        if objective**2 <= p*p*sum(b)**2:
            continue
        c1,c2 = [sum(b[j]*b[(j+l)%p] for j in range(p)) for l in (1,2)]
        left = 2*objective**2 - p*p*(2*p-c1-c2)
        assert left <= 0 or left**2 <= 5*(p*p*(c1-c2))**2
    return len(words)


def walk():
    # Two color bits, a four-vertex square, and a Hadamard coin.
    # Track integer amplitudes scaled by sqrt(2)^t.
    state = [[[0]*4 for _ in range(2)] for _ in range(4)]
    state[0][0][0] = 1
    contrasting = checks = 0
    for step in range(1,17):
        nxt = [[[0]*4 for _ in range(2)] for _ in range(4)]
        for u,c,z in product(range(4),range(2),range(4)):
            value = state[u][0][z] + (-1)**c*state[u][1][z]
            v = u ^ (1 << c)
            label = 0 if c == 0 and u < 2 else 1
            sign = -1 if label == 0 else 1
            nxt[v][c][z^(1 << label)] += sign*value
        state = nxt
        returned = []
        for mask in range(4):
            sums = [sum(sum(ampl*(-1)**parity(mask&z) for z,ampl in enumerate(row))**2
                        for row in coin) for coin in state]
            assert sum(sums) == (1 << step)
            assert sums[0] <= 1 << step
            returned.append(sums[0])
            checks += 1
        contrasting += len(set(returned)) > 1
    assert contrasting
    return checks,contrasting


if __name__ == '__main__':
    print('Exact signed switching identities:',switching())
    print('Zero signatures, total edges, global cycle rank:',*dense())
    print('Exact cyclic spectral bounds:',cyclic_fourier())
    print('Fourier-sector norms and steps with sector-dependent return:',*walk())
