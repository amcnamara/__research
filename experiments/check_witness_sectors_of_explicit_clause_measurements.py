"""Exact sector, rational dilation and deterministic three-reader tests on legal SAT answers."""

from itertools import combinations, product

from sympy import Matrix, Rational as R, diag, eye, kronecker_product, zeros

from check_recovery_from_disagreeing_clause_tuple_answers import ring
from check_seven_linear_filters_after_three_copy_erasures import noisy_dictator
from decoding_erased_three_and_five_label_sat_answers import omitted_rows
from reading_simultaneous_classical_sectors_of_supplied_measurements import (
    common_dilation, common_sectors, conditional_effects, deterministic_read, near_ground_density,
    old_word_sectors, rational_gram,
)
from repairing_disagreement_of_short_sat_lists import decode_conflicting, incidence_disagreements


def many_subspaces():
    clauses=ring(2)
    w0={i:int((i-1)%3==0) for i in range(1,7)}
    w1={**w0,1:0,2:1}
    x=Matrix([[0,1],[1,0]])
    z=diag(1,-1)
    # The first five dimensions hide two true words. The last block never shares a character.
    direction=Matrix([1,2,2,3,1,4,1])
    reflection=eye(7)-2*direction*direction.T/direction.dot(direction)
    ops={v:reflection*diag(*([1-2*w0[v]]*2+[1-2*w1[v]]*3+[x if v%2 else z]))*reflection
         for v in w0}
    read=old_word_sectors(ops)
    assert sorted((tuple(t.values()),d) for t,d,_ in read)==sorted([(tuple(w0.values()),2),(tuple(w1.values()),3)])
    for t,mult,vec in read:
        assert all(a*vec==(1-2*t[v])*vec for v,a in ops.items()) and not omitted_rows(clauses,t)
    # Different local multiplicities, two compatible outcomes and one label absent on the third party.
    operators=[diag(1,1,-1),diag(1,-1,-1),diag(1,-1)]
    proj=[{a:(eye(o.rows)+(1-2*a)*o)/2 for a in (0,1)} for o in operators]
    h=pair_cost(proj)
    assert h.rows-h.rank()==2*1*1+1*2*1
    missing=[{0:eye(2),1:zeros(2)},proj[1],{0:zeros(2),1:eye(2)}]
    assert pair_cost(missing).det()!=0
    return [(tuple(t.values()),d) for t,d,_ in read],h.rows,noisy_dictator(clauses,read[0][0])


def pair_cost(proj):
    dims=[next(iter(b.values())).rows for b in proj]
    h=zeros(dims[0]*dims[1]*dims[2])
    for i,j in combinations(range(3),2):
        for a,b in ((0,1),(1,0)):
            blocks=[eye(d) for d in dims]
            blocks[i],blocks[j]=proj[i][a],proj[j][b]
            h+=kronecker_product(*blocks)/3
    return h


def dilate_tests():
    counts=0
    for d in range(1,6):
        for s in range(1,9):
            b=Matrix(d,d,lambda i,j:R((1+i*s+3*j)%7-3,2+s))
            h=b.T*b
            gram=rational_gram(h)
            assert gram.T*gram==h
            counts+=1
    p=diag(1,R(2,3),0)
    off=Matrix([[1,0,0],[0,R(2,5),R(1,5)],[0,R(1,5),R(3,5)]])
    povm={0:{0:p,1:eye(3)-p},1:{0:off,1:eye(3)-off},2:{0:eye(3),1:zeros(3)}}
    real=common_dilation(povm)
    for q,effects in real.items():
        for a,h in effects.items():
            assert h==h.T and h*h==h and h[:3,:3]==povm[q][a]
        assert sum(effects.values(),zeros(h.rows))==eye(h.rows)
    out=common_sectors(povm)
    assert len(out)==1 and out[0][0]==dict.fromkeys(range(3),0) and out[0][1]==1
    return counts,h.rows


def exact_near_reader():
    old=[(1,2,3)]*3+[(-1,2,3)]*2
    words=({1:0,2:1,3:0},{1:1,2:0,3:1})
    assert all(not omitted_rows(old,w) for w in words)
    n=len(old)
    t=R(1,80)
    v=Matrix([1-t*t,2*t])/(1+t*t)
    p=v*v.T
    measures={q:{0:f,1:eye(2)-f} for q,f in enumerate([diag(1,0),p,p,diag(1,0),p])}
    assert not common_sectors(measures)
    avg={a:sum((effects[a] for effects in measures.values()),zeros(2))/n for a in (0,1)}
    h=pair_cost([avg]*3)
    precision=R(1,10**8)
    rho,(lo,hi)=near_ground_density(h,precision)
    energy=(h*rho).trace()
    assert 0<lo<energy<=lo+precision and h.det()>0 and rho.trace()==1
    reduced=Matrix(2,2,lambda a,b:sum(rho[4*a+j,4*b+j] for j in range(4)))
    checks={(q,s):{(0,1):R(1,n*n),(1,0):R(1,n*n)} for q,s in product(range(n),repeat=2)}
    order=[0,1,2,3,4]
    table,initial,actual=deterministic_read(measures,order,checks,reduced)
    # Every complete question uses its first indexed clause to select one of the two legal words.
    answers={}
    for q in product(range(n),repeat=3):
        w=words[table[q[0]]]
        answers[q]=(sum(w[abs(lit)]<<(3*i+j) for i,k in enumerate(q) for j,lit in enumerate(old[k])),)
    literal=incidence_disagreements(old,answers,(3,))[(0,1,2)]
    w,stats=decode_conflicting(old,answers)
    assert literal==actual==0 and not omitted_rows(old,w) and stats[0]==125
    # Compare the Heisenberg costs to every sequential branch, also with asymmetric costs and self-pairs.
    prices={(a,b):{(x,y):R(2+x+3*y+(a==b),125) for x,y in product((0,1),repeat=2)}
            for a,b in product(range(n),repeat=2)}
    stages=conditional_effects(measures,order,prices)
    def recurse(k,record,state):
        predicted=sum((values[tuple(record[q] for q in names)] for names,values in stages[k]),zeros(2))
        if k==n:
            amount=sum(vals[record[q],record[s]] for (q,s),vals in prices.items())*state.trace()
        else:
            amount=0
            for a,op in measures[order[k]].items():
                amount+=recurse(k+1,{**record,order[k]:a},op*state*op)
        assert amount==(predicted*state).trace()
        return amount
    recurse(0,{},reduced)
    return float(energy),float(initial),actual,len(answers),noisy_dictator(old,w)


if __name__=="__main__":
    print("Hidden words and multiplicities, full Hilbert dimension, original noisy verifier",many_subspaces())
    print("Exact rational Gram factors and common dilation dimension",dilate_tests())
    print("Near-ground rejection, expected read cost, resolved table cost, complete questions, verifier",exact_near_reader())
