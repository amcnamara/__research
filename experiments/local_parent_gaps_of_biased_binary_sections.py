"""Exact phase-twist controls for local tests of a coherent ten-symbol section."""

from fractions import Fraction as F
from itertools import combinations, product

from biased_binary_sections_of_the_ten_symbol_verifier import SYMBOLS, local_chart, projection


def bit(x,i):
    return x >> i & 1


def cut(x,edges):
    return sum(bit(x,i)!=bit(x,j) for i,j in edges)


def dot(u,v):
    return sum(x*y for x,y in zip(u,v))


def phase(x,n):
    return 1 if 2*x.bit_count()>n else -1


def blocks(n,sites):
    """Computational basis fibres at one fixed complement assignment."""
    mask = sum(1<<i for i in sites)
    offsets = [sum(v<<i for v,i in zip(values,sites)) for values in product((0,1),repeat=len(sites))]
    return [[x|y for y in offsets] for x in range(1<<n) if x&mask==0]


def local_term(target, vector, fibres, positive_entry=False):
    """Norm-one projectors annihilating the target, with rational matrix entries."""
    result = [F(0)]*len(vector)
    for fibre in fibres:
        u = [target[x] for x in fibre]
        v = [vector[x] for x in fibre]
        if positive_entry:
            assert len(fibre)==4
            # This projector has positive off-diagonal element (0,1).
            w = [u[1]*u[2],u[0]*u[2],-2*u[0]*u[1],F(0)]
            assert dot(w,u)==0 and w[0]*w[1]>0
            c = dot(w,v)/dot(w,w)
            local = [c*y for y in w]
        else:
            c = dot(u,v)/dot(u,u)
            local = [y-c*z for y,z in zip(v,u)]
        for x,y in zip(fibre,local):
            result[x] = y
    return result


def triangle_native(a):
    edges = list(combinations(range(3),2))
    total = F(0)
    for x,z in product(range(8),repeat=2):
        violations = 0
        for j,(u,v) in enumerate(edges):
            l,r,b = bit(x,u),bit(x,v),bit(z,j)
            for literals in [(1-l,r),(l,1-r)]:
                for private in (b,1-b):
                    violations += 2*int(not any(literals+(private,)))
        assert violations==2*cut(x,edges)
        total += a**violations
    assert total == 8*sum(a**(2*cut(x,edges)) for x in range(8))
    for mask in range(1<<10):
        for j in range(10):
            assert projection(mask)^projection(mask^(1<<j)) == SYMBOLS[j]
    return 64


def one_pad(a):
    n = 7
    edges = list(combinations(range(n),2))
    target = [a**cut(x,edges) for x in range(1<<n)]
    Z = dot(target,target)
    phi = [phase(x,n)*v for x,v in enumerate(target)]
    assert dot(target,phi)==0 and dot(phi,phi)==Z
    band = {x for x in range(1<<n) if abs(2*x.bit_count()-n)<=2}
    p = sum(target[x]**2 for x in band)/Z
    assert p**5 <= (32*a)**n/32
    terms = [blocks(n,[i]) for i in range(n)]
    energy = sum(dot(phi,local_term(target,phi,term)) for term in terms)/Z
    assert 0<energy<=2*n*p
    vec = phi
    for t,term in enumerate(terms,1):
        h = local_term(target,vec,term)
        vec = [x-2*y for x,y in zip(vec,h)]
        difference = [x-y for x,y in zip(phi,vec)]
        assert dot(vec,vec)==Z and dot(difference,difference)/Z<=4*t*t*p
    return p, energy


def many_pads(a):
    n = 3
    edges = list(combinations(range(n),2))
    single = [a**cut(x,edges) for x in range(1<<n)]
    p = sum(z*z for x,z in enumerate(single) if abs(2*x.bit_count()-n)<=2)/dot(single,single)
    target = [single[x&7]*single[x>>3] for x in range(64)]
    Z = dot(target,target)
    twists = [[z*(phase(x&7,n) if i&1 else 1)*(phase(x>>3,n) if i&2 else 1)
               for x,z in enumerate(target)] for i in range(4)]
    assert all(dot(u,v)==(Z if i==j else 0)
               for i,u in enumerate(twists) for j,v in enumerate(twists))
    terms = [(blocks(6,[i]),False) for i in range(6)]+[(blocks(6,[0,4]),True)]
    energies = []
    for twist in twists:
        energy = sum(dot(twist,local_term(target,twist,scope,pos)) for scope,pos in terms)/Z
        assert 0<=energy<=2*len(terms)*2*p
        energies.append(energy)
    assert energies[0]==0 and all(energies[1:])
    assert sum(energies)<=4*2*len(terms)*2*p
    return len(twists)


if __name__ == '__main__':
    _,a,_ = local_chart(F(1,97))
    assert 0<a<F(1,32)
    print(f'{triangle_native(a)} padded raw words and 10,240 section-bit changes verified.')
    p,energy = one_pad(a)
    print(f'Seven-vertex control: band mass {float(p):.3e}, Rayleigh excess {float(energy):.3e}; '
          'all seven ordered reflection bounds passed.')
    print(f'{many_pads(a)} orthogonal two-pad characters passed the positive-off-diagonal '
          'projector and low-trace tests.')
