"""Exact small reply transitions, packing attack and constants in the large bound."""
from collections import Counter
from fractions import Fraction as F
from itertools import product

from dense_checks_on_numbered_demand_intervals import Dense,checks,columns
from crossed_charge_graphs_with_separate_token_pools import bit


def dot(x,y):
    return sum(i*j for i,j in zip(x,y,strict=True))


def transition():
    # At three excess variables the full target z_i = -1 mod 15 is
    # impossible. Carry the predicted characters before answering 15w.
    S = list(product(range(14),repeat=3))
    known = [(0,0,0)]
    for w in ((1,1,1),(1,2,3),(1,0,0)):
        new = [tuple((a+j*b)%15 for a,b in zip(row,w))
               for row in known for j in range(15)]
        assert len(set(new))==len(new)
        modes = Counter(15*dot(x,w) for x in S)
        best = [s for s,k in modes.items() if k==max(modes.values())]
        T = [x for x in S if (dot(w,x)+sum(w))%15==0]
        # Sum the character phases as an integer polynomial modulo
        # 1-X+X^3-X^4+X^5-X^7+X^8 (the fifteenth cyclotomic).
        h = Counter(sum((a+1)*b for a,b in zip(x,row))%15
                    for x in S for row in new)
        for j in range(14,7,-1):
            for i,u in enumerate((1,-1,0,1,-1,1,0,-1,1)):
                h[j-8+i] -= h[j]*u
        assert all(h[i]==0 for i in range(1,15))
        assert h[0]==len(new)*len(T)
        if len(known)==1:
            assert best==[285,300]
            assert all((s//15+sum(w))%15 for s in best)
        if not T:
            assert len(known)==225
            print('impossible after last question',w,len(S),len(new))
            return
        replies = Counter(15*dot(x,w) for x in T)
        s = min(k for k in replies if replies[k]==max(replies.values()))
        print('index, previous, possible, modes, reply, remaining',
              len(new),len(S),len(T),best,s,replies[s])
        S = [x for x in T if 15*dot(x,w)==s]
        assert (s//15+sum(w))%15==0
        assert all((dot(x,row)+sum(row))%15==0 for row in new for x in S)
        known = new
    raise AssertionError('three independent requirements cannot survive')


def packing():
    # No need to name the actual bits once the answers force the excesses.
    matrices = {q:checks(q,c) for q,c in columns().items()}
    values = ([0]*110,[13]*110,[2]*110,[4]*110,
              [(11*i+7)%14 for i in range(110)])
    for kappa in (0,1):
        p = Dense(matrices,kappa)
        for v in values:
            z = p.controls(kappa,p.word([13*kappa]*110))
            z.update({abs(a):b^int(a<0) for a,b in zip(p.mask,p.word(v))})
            for width in (4,110):
                answers = []
                out = []
                for j in range(0,110,width):
                    cols = p.pools[j:j+width]
                    names = {p.mask[i]:15*14**h for h,g in enumerate(cols) for i in g}
                    a = sum(w*bit(z,i) for i,w in names.items())
                    assert a%15==0
                    t = a//15-60*sum(14**i for i in range(len(cols)))
                    for _ in cols:
                        t,c = divmod(t,14)
                        out.append(c)
                    assert not t
                    answers.append(a)
                assert out==v
                for beta in (0,1):
                    wrong = [q for q in matrices if any(
                        (dot(out,row)+(kappa+beta)*sum(row))%q for row in matrices[q])]
                    if beta!=kappa:
                        assert wrong
                    if beta==kappa and v==[13*kappa]*110:
                        assert not wrong
                if v==values[-1]:
                    print('packed sign, width, count, largest answer bits',
                          kappa,width,len(answers),max(answers).bit_length())


def estimates():
    # Exponents are base two. The analytic 1+x <= 2^(2x) is used only
    # for the Hamming ball bound; check the finite inequalities exactly.
    assert 15*14**100 < 15**100
    assert F(2*14,2**14)+F(14,2**18)<F(1,512)
    assert F(3600,2**32)<F(1,2**18)
    assert 15<14**2
    # Linear and quadratic inequalities at all n >= 2^48.
    # r >= n/128; B=floor(n/2^48), K=256B.
    assert F(1,100)-F(1,2**48)>F(1,128)
    assert 1+F(3,2**48)+256*(F(37,2**48)+F(1,512)-F(1,128)) < -F(1,4)
    # e^(-2R^2/7) < 2^(-n/2^34) < 2^(-4K-4T-2B-1).
    assert F(2,7*2**32)>F(1,2**34)
    assert F(4*256+2+1,2**48)+F(4,2**40)<F(1,2**34)
    for n in (2**48,2**48+105,2**54-1,2**60):
        b,k,t,r = n//2**48,256*(n//2**48),n//2**40,n//100
        assert 1+(n+2)*b+(37*b+F(n,512)-r)*k < -F(n*b,4)
        assert n//2**34>4*(k+t)+2*b+1
        print('groups, adaptive budget, unrestricted continuation',n,b,t)


if __name__=='__main__':
    estimates()
    transition()
    packing()
