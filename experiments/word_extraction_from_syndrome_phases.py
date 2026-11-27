"""Finite Fourier controls for syndrome phases and affine-leaf word proposals."""
from fractions import Fraction as F
from itertools import product
from math import prod


def sign(x):
    return (-1)**(x.bit_count() % 2)


def linear(columns, z):
    out = 0
    for i,c in enumerate(columns):
        if z >> i & 1:
            out ^= c
    return out


def walsh(values):
    return [sum(sign(x & y)*v for x,v in enumerate(values)) for y in range(len(values))]


def phase_controls():
    # Rank three with one dependent edge. Its kernel generator is 1111.
    columns = [1,2,4,7]
    k, v = 15, 1
    count = 0
    for truth in range(256):
        amplitudes = [[0]*8 for _ in range(2)]
        for z in range(16):
            s = linear(columns,z)
            phi = (truth >> s) & 1
            d = s ^ (k if (phi ^ ((s&v).bit_count()%2)) else 0)
            r = z^d
            assert r in (0,k) and linear(columns,d)==s
            amplitudes[int(r==k)][s] = sign(v&z)
        projected = [sum(z*z for z in pair) for pair in zip(*map(walsh,amplitudes))]
        phase = [1-2*((truth>>s)&1) for s in range(8)]
        assert projected == [2*x*x for x in walsh(phase)]
        count += len(projected)
    return count


def anf(truth):
    for j in range((len(truth)-1).bit_length()):
        for m in range(len(truth)):
            if m>>j & 1:
                truth[m] ^= truth[m^(1<<j)]
    return {i for i,b in enumerate(truth) if b}


def gauss(terms):
    scale = F(1)
    while True:
        edge = next((m for m in terms if m.bit_count()==2), None)
        if edge is None:
            return 0 if any(terms-{0}) else scale*(-1 if 0 in terms else 1)
        x = edge & -edge
        y = edge^x
        rest = {m for m in terms if not m & edge}
        a = [m^x for m in terms-{edge} if m & x]
        b = [m^y for m in terms-{edge} if m & y]
        for j,k in product(a,b):
            rest.symmetric_difference_update([j|k])
        terms = rest
        scale /= 2


def cubic_controls():
    n=5
    total=0
    for seed in range(19):
        monomials=[m for m in range(1<<n) if m.bit_count()<=3 and (m*13+seed*7)%19<8]
        truth=[sum(m&x==m for m in monomials)%2 for x in range(1<<n)]
        vals=walsh([(-1)**v for v in truth])
        for u in range(1<<n):
            terms=anf([truth[x]^truth[x^u] for x in range(1<<n)])
            assert all(m.bit_count()<=2 for m in terms)
            assert gauss(terms)==F(sum(sign(u&y)*w*w for y,w in enumerate(vals)),1<<(2*n))
            total+=1
    return total


def leaf_controls():
    columns = [1,2,3]
    # Three cells s0=0, s0=1 & s1=0, s0=s1=1.
    rules=[([1],0,[1,6],3),([1,2],1,[2,5],2),([1,2],3,[3,1],0)]
    nsites=2
    checked=strict=0
    for a in [[(2,1),(1,-3),(-1,2)],[(1,1)]*3,[(0,1),(1,2),(3,-1)]]:
        amps=[prod(pair[(z>>i)&1] for i,pair in enumerate(a)) for z in range(8)]
        norm=sum(v*v for v in amps)
        def cell(s,forms):
            return sum(((s&f).bit_count()%2)<<i for i,f in enumerate(forms))
        def label(z,j,offset):
            s=linear(columns,z)
            return s | ((z^linear(rules[j][2],s)^offset)<<nsites)
        actual=[0]*32
        mixture=[F()]*32
        for z,amp in enumerate(amps):
            s=linear(columns,z)
            j=next(i for i,(forms,pattern,_,_) in enumerate(rules) if cell(s,forms)==pattern)
            actual[label(z,j,rules[j][3])]+=amp
        q=[F(v*v,32*norm) for v in walsh(actual)]
        for j,(forms,_,_,offset) in enumerate(rules):
            for mask in range(1<<len(forms)):
                lam=linear(forms,mask)
                tmp=[0]*32
                for z,amp in enumerate(amps):
                    tmp[label(z,j,offset)]+=amp*sign(lam&linear(columns,z))
                probs=[F(v*v,32*norm) for v in walsh(tmp)]
                # Independent Fourier bits and a uniform dual fiber.
                for w in range(32):
                    prob=F(1,4)
                    for i,pair in enumerate(a):
                        bit=(sign(w & label(1<<i,j,0))*sign(lam & columns[i]) < 0)
                        prob*=F((pair[0]+(-1)**bit*pair[1])**2,
                                2*(pair[0]**2+pair[1]**2))
                    assert prob==probs[w]
                    mixture[w]+=prob/(len(rules)*(1<<len(forms)))
                    checked+=1
        assert sum(mixture)==sum(q)==1
        assert all(p<=len(rules)**2*r for p,r in zip(q,mixture))
        strict+=sum(p>r for p,r in zip(q,mixture))
    assert strict
    return checked,strict


def seed_extraction():
    # Three repeated two-literal tests. Full enumeration of the iid test
    # choices is small in this control; the proof uses an expander for scale.
    cols=[0b110,0b011,0b101,0b100,0b001]
    biases=[F(1,3),F(1,4),F(2,3),F(1,2),F(1,2)]
    forbidden=[(0b011,0b001),(0b110,0b100),(0b101,0)]
    checks=0
    for offset in range(8):
        law={}
        for seed in range(32):
            word=linear(cols,seed)^offset
            mass=prod(p if seed>>i&1 else 1-p for i,p in enumerate(biases))
            passed=sum((word&mask)!=value for mask,value in forbidden)
            law[seed]=(mass,F(passed,3)**4)
        def score(prefix,depth):
            items=[(mass,val) for seed,(mass,val) in law.items()
                   if seed&((1<<depth)-1)==prefix]
            return sum(mass*val for mass,val in items)/sum(mass for mass,_ in items)
        prefix=0
        for d in range(5):
            parent=score(prefix,d)
            children=[score(prefix,d+1),score(prefix|1<<d,d+1)]
            assert parent==(1-biases[d])*children[0]+biases[d]*children[1]
            prefix|=int(children[1]>children[0])<<d
            checks+=1
        assert law[prefix][1]>=score(0,0)
        assert law[prefix][1]==1
    return checks


if __name__ == "__main__":
    print("single-direction phase output probabilities:",phase_controls())
    print("cubic derivative character checks:",cubic_controls())
    print("affine encoded proposals and strict interference outcomes:",leaf_controls())
    print("biased-seed conditional word choices:",seed_extraction())
