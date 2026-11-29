"""Compare compressed state preparation and solvers to the full labelled residual operators."""

from itertools import product
from math import prod

import numpy as np
from sympy import Matrix, Rational as R, diag, eye

from check_state_optimization_on_the_guarded_pauli_clauses import pair_acceptance, printed_sites, guarded, square_contexts
from optimizing_the_repeated_two_qubit_clause_state import histogram_operator, near_optimal_amplitudes, one_pair, parity_zero_blocks


def compare_matrices():
    old=pair_acceptance(printed_sites(guarded([(1,2,3)],square_contexts())))
    assert one_pair(1)==old and one_pair(0)==eye(16)
    columns=0
    for u,loss in ((1,R(0)),(1,R(1)),(2,R(1,3)),(3,R(3,5))):
        blocks=parity_zero_blocks(loss)
        names,counts,h=histogram_operator(blocks,u)
        gram=diag(*(R(1,k) for k in counts))
        assert gram*h==h.T*gram
        z=Matrix(16,1,lambda i,j:(i*i+7*i+1)%13-6)
        products=Matrix([prod(z[i] for i in name) for name in names])
        transformed=h.T*products
        linear=[h*z for h in blocks]
        for j,name in enumerate(names):
            assert transformed[j]==sum(prod(v[i] for i in name) for v in linear)/3
            columns+=1
        if u==2:
            small=np.array(h,dtype=float)
            roots=np.sqrt(np.array(counts))
            sym=small*roots[None,:]/roots[:,None]
            assert np.allclose(sym,sym.T)
            raw=[np.asarray(t,dtype=float) for t in blocks]
            full=sum(np.kron(t,t) for t in raw)/3
            assert abs(np.linalg.eigvalsh(sym)[-1]-np.linalg.eigvalsh(full)[-1])<1e-12
    return columns


def supplied_state():
    names,counts,h=histogram_operator(parity_zero_blocks(R(1,3)),1)
    v,score,(lo,hi)=near_optimal_amplitudes(h,counts,R(1,1000000))
    expected=1-(7-6**.5)/324
    assert float(lo)<expected<float(hi) and expected-float(score)<1e-6
    # On the full computational basis insert the fourth pair parity and put zero off the selected block.
    v2=np.asarray(v,dtype=float).ravel()
    v2=v2/np.linalg.norm(v2)
    full=np.zeros(64)
    for k,(i,j) in enumerate(product(range(4),repeat=2)):
        full[16*i+4*j+(i^j)]=v2[k]
    return len(v),float(score),np.linalg.norm(full)


if __name__=="__main__":
    print("Full histogram columns checked by literal homogeneous evaluations",compare_matrices())
    print("Prepared nonnegative amplitudes, attained score, full state norm",supplied_state())
