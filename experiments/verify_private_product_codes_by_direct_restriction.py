"""Check ranks and every output on small arbitrary pairs, including constants."""
from random import Random

from retaining_product_pairs_through_private_linear_pins import (
    evaluate_pairs,balanced,basis,units,moments,evaluate,bits)
from check_a_fixed_prime_host_on_both_public_signs import all_corners
from checking_a_mixed_guard_path_without_translations import odd_center


def oracle(n,P,E,Q,x):
    return (all(not evaluate(a,x) or not evaluate(b,x) for a,b in P)
            and not any(evaluate(f,x) for f in E+Q))


def by_normals(P,E,U):
    # Directly charge the two normal spans modulo all the affine equations.
    K=[sum(f-{0}) for f in E]
    A=[sum(f-{0}) for pair in P for f in pair]
    def side(b):
        return len(basis(K+[v for j,v in enumerate(A) if (U>>j)&1==b]))
    return side(0)+side(1)-len(basis(K+A))-len(basis(K))


def small():
    rng=Random(9892)
    counts=[0]*4
    for n in range(9):
        names=units(n)
        def select(U):
            return {z for z in U if rng.randrange(2)}
        def form():
            return select([0]+names)
        for i in range(120):
            m=rng.randrange(9)
            P=[(form(),form()) for _ in range(m)]
            if m and i%4==0:
                P[0]=(set(),{0})
            if m>1 and i%6==0:
                P[1]=(P[0][1],P[0][1])
            if m>3 and i%7==0:
                P[3]=P[2]
            E=[form() for j in range(i%4)]
            if i%9==0:
                E.append({0})
            Q=[select([0]+names+[a|b for a in names for b in names if a<b])
               for _ in range((i//4)%4)]
            T=balanced(tuple(rng.sample(range(m),m))) if m else None
            true={x for x in range(1<<n) if oracle(n,P,E,[],x)}
            ok={x for x in true if oracle(n,P,E,Q,x)}
            log=[]
            code,words=evaluate_pairs(n,P,E,T,later=True,log=log)
            assert (code=='verified')==bool(true) and set(words)<=true
            assert len(words)==len(basis(moments(n,x) for x in true))
            if log:
                for U,rank,live,_ in log:
                    assert by_normals(P,E,U)==rank
                    assert live<=1<<rank
            tag,Y=evaluate_pairs(n,P,E,T,Q)
            assert tag==('verified' if ok else 'empty')
            assert set(Y)<=ok and bool(Y)==bool(ok)
            counts=[a+b for a,b in zip(counts,(1,bool(true),bool(ok),len(log)))]
    print("cases,base,all tests,cuts",counts,flush=True)


def loss():
    # Tree edges of the path show a cost of one each at both endpoints.
    P=[({1},{2}),({2},{4}),({4},{8})]
    T=(0,(1,2))
    for E in ([],[{1,8}],[{1,8},{0,1}]):
        log=[]
        tag,W=evaluate_pairs(4,P,E,T,log=log)
        assert tag=='verified'
        print('path',W,[w for _,w,_,_ in log])
    assert W==[9]
    assert evaluate_pairs(4,P,[{1,8}],T,limit=1)==('outside',[])
    # A known product requiring a direction outside the product span.
    assert evaluate_pairs(6,P,[{1,8},{0,1}],T,[{0,48}])==('verified',[57])
    for s in (4,8,12,20):
        n=2*s+1
        z=1<<(n-1)
        P=[({1<<i},{1<<(i+s)}^({2<<i} if i+1<s else set())) for i in range(s)]
        P+=[({1<<(i+s)},{z}) for i in range(s)]
        T=balanced(tuple((i,i+s) for i in range(s)))
        for b in (0,1):
            log=[]
            tag,W=evaluate_pairs(n,P,[{z,0}]*b,T,[{0,1}]*b,log=log)
            assert tag=="verified" and W==([z+1] if b else [0])
            assert max(v[1] for v in log)==3-b
            print("chain",s,b,W,max(v[1] for v in log),max(v[2] for v in log))


if __name__=="__main__":
    small()
    loss()
    all_corners()
    odd_center()
