"""Small exact joint Fourier marginals, local shift cosets and isolation controls."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product


def parity(x):
    return x.bit_count() % 2


def row_spectrum(table):
    size=len(table)
    law=Counter()
    for w in range(size):
        amplitudes=Counter()
        for x,label in enumerate(table):
            amplitudes[label] += (-1)**parity(x & w)
        for label,v in amplitudes.items():
            law[w,label] = Q(v*v,size*size)
    return law


def span(generators):
    space=[0]
    for g in generators:
        space += [x ^ g for x in space]
    return space


def local_coeff(table,w,label):
    return Q(sum((-1)**parity(w & y) for y,value in enumerate(table) if value==label),len(table))


def projected_checks():
    nr, ny = 8, 8
    checked = 0
    for seed in range(8):
        fs=[]
        for r in range(nr):
            m,s=(r+1)%ny,(3*r+seed)%ny
            fs.append([((parity(m & y) & (parity(s & y) ^ (r&1))) +
                        2*(parity((m ^ s)&y) ^ ((seed >> 1)&1))) for y in range(ny)])
        actual=row_spectrum([f for tab in fs for f in tab])
        coefficients={(r,w,l):local_coeff(fs[r],w,l) for r,w,l in product(range(nr),range(ny),range(4))}
        for gens in [(),(3,),(1,5),(3,5),(1,2,4)]:
            U=span(gens)
            h=len(U)
            projected=Counter()
            for (row,l),mass in actual.items():
                addr,data=divmod(row,ny)
                proj=sum(parity(g & addr) << j for j,g in enumerate(gens))
                projected[proj,data,l] += mass
            computed=Counter()
            for r0 in range(nr):
                for z,w,l in product(range(h),range(ny),range(4)):
                    vals=[coefficients[r0 ^ u,w,l] for u in U]
                    p=sum((-1)**parity(z & j)*v for j,v in enumerate(vals))**2 / h**2
                    q=sum(v*v for v in vals)/h**2
                    assert p<=h*q
                    computed[z,w,l] += p/nr
            assert computed == projected
            checked += h*ny*4
        for u in range(nr):
            shared=set()
            for w in range(ny):
                if any(coefficients[r,w,l]*coefficients[r ^ u,w,l] for r,l in product(range(nr),range(4))):
                    shared.add(w)
            values=[sum(fs[r][y]==fs[r ^ u][y ^ v] for r,y in product(range(nr),range(ny))) for v in range(ny)]
            for v in range(ny):
                for g in range(ny):
                    if all(not parity(w&g) for w in shared):
                        assert values[v] == values[v^g]
            for r in range(nr):
                allowed={v for v in range(ny) if all(fs[r][y]==fs[r ^ u][y ^ v] for y in range(ny))}
                assert all(x ^ y ^ z in allowed for x,y,z in product(allowed,repeat=3))
    return checked


def disjoint_rows():
    # Row masks (1,r) all have a fixed nonzero first coordinate and are distinct.
    rsize,ysize=8,16
    table=[parity(y & (8+r)) for r,y in product(range(rsize),range(ysize))]
    law=row_spectrum(table)
    for r,w,l in product(range(rsize),range(ysize),range(2)):
        if w==0:
            expected=Q(1,4) if r==0 else 0
        elif w>=8:
            expected=Q(1,4*rsize**2)
        else:
            expected=0
        assert law[r*ysize+w,l] == expected
    return rsize*ysize*2


def isolation():
    domain=4
    cases=0
    for s in range(1,1 << domain):
        points=[x for x in range(domain) if s >> x & 1]
        ell=next(e for e in range(1,4) if 2*len(points)<=2**e<=4*len(points))
        hits,total=0,0
        for masks in product(range(2*domain),repeat=ell):
            n=sum(all(parity((m % domain)&x) == (m//domain) for m in masks) for x in points)
            hits+=n==1
            total+=1
        assert Q(hits,total)>=Q(3,16)
        cases+=total
    return cases


def distinct_scope_pin():
    sites = range(7)
    lines = {
        frozenset((i, (i + 1) % 7, (i + 3) % 7)): i
        for i in sites
    }
    clauses = {}
    for triple in combinations(sites, 3):
        scope = sum(1 << site for site in triple)
        center = lines.get(frozenset(triple))
        forbidden = scope if center is None else 1 << center
        clauses[scope] = forbidden
    assert len(lines) == 7 and len(clauses) == 35
    assert all(sum(bool(scope & (1 << i)) for scope in clauses) == 15 for i in sites)
    for word in range(1 << 7):
        passes = all(word & scope != bad for scope, bad in clauses.items())
        assert passes == (word == 0)
    return 1 << 7


if __name__ == '__main__':
    print('projected Fourier output and label probabilities', projected_checks())
    print('full-rank address tests with disjoint data rows', disjoint_rows())
    print('affine isolation table cases', isolation())
    print('distinct-scope zero gadget words', distinct_scope_pin())
