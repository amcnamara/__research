"""Score complete state-only pair operators for opposite SAT promises and their repetitions."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product

import numpy as np
from sympy import Matrix, Poly, Rational, eye, kronecker_product, sqrt, symbols, zeros

from check_magic_square_rows_in_the_folded_pivot_test import UNIT, atoms, guarded, scope_and_missing
from check_odd_right_labels_on_the_zero_noise_folded_sat_test import contradictory_source, false
from contextual_plane_relaxation import I2, X, XZ, Z, ZERO, kron, square_contexts
from expanding_the_clause_walk_by_rewiring_unused_helpers import split_occurrences_on_expander


def promise_pair():
    bad=contradictory_source()
    good=bad.copy()
    good[12]=(-4,-2,-3)
    good[13]=(-1,-6,-8)
    return good,bad


def printed_sites(form):
    stream=tuple(form.ops[abs(v)] for row in form.rows for v in row)
    return stream+(UNIT,)*len(stream)


def checked_print(form):
    rows,groups=split_occurrences_on_expander(form.rows)
    sites=printed_sites(form)
    for v,clones in groups.items():
        assert all(sites[z-1]==form.ops[v] for z in clones)
    for row in set(rows):
        scope,miss=scope_and_missing(row)
        assert atoms(tuple(sites[z-1] for z in scope))[miss]==ZERO
    return rows,sites


def promise_checks():
    good,bad=promise_pair()
    counts=[]
    for old in (good,bad):
        counts.append(Counter(sum(false(r,dict(enumerate(w,1))) for r in old) for w in product((0,1),repeat=9)))
    assert (min(counts[0]),min(counts[1]))==(0,1)
    forms=[guarded(o,square_contexts()) for o in (good,bad)]
    assert forms[0].ops==forms[1].ops and len(forms[0].ops)-1==1224
    (pos,operators),(neg,bad_ops)=map(checked_print,forms)
    assert pos!=neg and operators==bad_ops and len(operators)==8640
    witness={i:int(i<=3) for i in range(1,10)}
    assert [sum(false(row,witness) for row in old) for old in (good,bad)]==[0,1]
    for idx,old in enumerate((good,bad)):
        # The classical prefix bits are evaluated from the actual witness independently of the Pauli table.
        f=guarded([tuple(-v if witness[abs(v)] else v for v in row) for row in old],square_contexts())
        for i in witness:
            f.bits[i]=witness[i]
        word=[f.bits[abs(v)] for row in forms[idx].rows for v in row]
        named=dict(enumerate(word+[0]*len(word),1))
        assert sum(false(row,named) for row in (pos,neg)[idx])==idx
    return operators,counts[0][0]


def pair_acceptance(operators):
    weights=Counter(operators)
    g=zeros(16)
    for a,k in weights.items():
        op=Matrix(4,4,a)/8
        g+=k*(eye(16)+kronecker_product(op,op))
    return g/(2*len(operators))


def bell_geometry(g):
    # Column j of V_i is the Bell vector on a specified pair with spectator state j.
    pairs=list(combinations(range(3),2))
    isos=[]
    for i,j in pairs:
        k=3-i-j
        w=zeros(64,4)
        for z in product(range(4),repeat=3):
            if z[i]==z[j]:
                w[16*z[0]+4*z[1]+z[2],z[k]]=Rational(1,2)
        isos.append(w)
    def embedded(matrix,i,j):
        out=zeros(64)
        k=3-i-j
        for a,b in product(product(range(4),repeat=3),repeat=2):
            if a[k]==b[k]:
                out[16*a[0]+4*a[1]+a[2],16*b[0]+4*b[1]+b[2]]=matrix[4*a[i]+a[j],4*b[i]+b[j]]
        return out
    pair_ops=[embedded(g,*p) for p in pairs]
    a,b=g.trace()/16,(g*g).trace()/16
    for i,w in enumerate(isos):
        assert pair_ops[i]*w==w
        for j,v in enumerate(isos):
            if i==j:
                continue
            assert w.T*v==eye(4)/4
            assert w.T*pair_ops[j]*w==a*eye(4)
            assert w.T*pair_ops[j]**2*w==b*eye(4)
            assert w.T*pair_ops[3-i-j]*v==w.T*v
    return pair_ops,isos,a,b


def eigenvalues_and_repeats(operators):
    g=pair_acceptance(operators)
    vals=[]
    for x,z in product((I2,X,Z,XZ),repeat=2):
        v=Matrix(kron(x,z))
        ev=(v.T*g*v)[0]/4
        assert g*v==ev*v
        vals.append(ev)
    frac=F(sum(all(v>0 for v in r) for r in promise_pair()[0]),15)
    assert sum(vals)/16==Rational(15,16)-Rational(frac)/24
    assert max(vals)==1 and vals.count(1)==1 and max(e for e in vals if e!=1)<=Rational(17,18)
    ops,isos,a,b=bell_geometry(g)
    # The two total Z parities decompose the 64 coordinates into four equivalent blocks.
    h=sum(ops,zeros(64))/3
    ids=[[i for i in range(64) if ((i//16)^((i//4)%4)^(i%4))==j] for j in range(4)]
    l=symbols('l')
    scale_factor=3*2*len(operators)
    polynomials=[]
    for js in ids:
        assert all(h[i,k]==0 for i in js for k in set(range(64))-set(js))
        polynomials.append(Poly((h.extract(js,js)*scale_factor).charpoly(l).as_expr(),l))
    assert len(set(polynomials))==1
    intervals=polynomials[0].intervals(eps=Rational(1,100000))
    left,right=intervals[-1][0]
    root=49440+96*sqrt(66)
    assert left<root<right and polynomials[0].eval(root).simplify()==0
    optimum=[float(1-x/scale_factor) for x in (right,left)]
    # Evaluate a coherent symmetric superposition of all three Bell-pair choices on the full game.
    for u in range(1,17):
        overlap=Rational(1,4)**u
        amplitude=(1+2*a**u+6*overlap)/(3*(1+2*overlap))
        assert amplitude>(1+2*a**u)/3 and amplitude<=(1+2*Rational(47,48)**u)/3
    # Directly apply the two-copy 4096-dimensional average without storing its dense tensor.
    vectors=[np.array(w[:,0],dtype=float).ravel() for w in isos]
    state=sum(np.outer(v,v) for v in vectors)
    images=[np.array(o,dtype=float) for o in ops]
    measured=sum(np.vdot(state,o@state@o.T) for o in images)/(3*np.vdot(state,state))
    assert abs(measured-float((1+2*a*a+Rational(6,16))/(3*(1+Rational(2,16)))))<1e-13
    return sorted(vals),a,b,optimum,polynomials[0].factor_list()


if __name__=="__main__":
    sites,good_words=promise_checks()
    vals,a,b,opt,poly=eigenvalues_and_repeats(sites)
    print("Identical named matrices, verified printed rows across both promises, satisfying old words",
          len(sites),28800,good_words)
    print("Pair spectrum",Counter(vals),"Bell first and second moments",a,b)
    print("Certified one-copy optimal rejection interval",opt,"scaled block factors",poly)
