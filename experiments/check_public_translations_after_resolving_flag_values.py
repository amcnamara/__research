"""Every comparison receives only the public equations or their signed encoding."""

from itertools import combinations

from check_all_affine_moves_against_the_public_directions import answers,allmoves,public
from check_the_public_directions_before_restricting_a_mixed_system import controls
from choosing_an_affine_retraction_of_mixed_public_equations import (
    acquire,bits,candidates,evaluate,low,restrict,solve as before,terms,units)
from filtering_a_hidden_binary_system_by_one_more_quadratic import filtered
from finding_a_public_retraction_from_an_enlarged_space_of_forms import read,solve
from growing_product_conditions_with_a_hidden_free_choice import encode,linear_chart,mixed
from reading_switch_witnesses_at_the_actual_public_address_rows import Field,Selector,probe
from recovering_public_patterns_for_hidden_trigger_products import basis,solve as patterns
from repairing_private_pairs_on_a_common_quadratic_space import solve as pairs
from returning_one_public_word_after_retracting_dependent_products import calls,packet
from separating_one_mixed_quadratic_by_polar_minors import split
from testing_affine_identities_when_the_mixed_polar_has_rank_two import pullback


def isolated(r):
    s = 2*r
    return mixed([{x|(1<<s)} for x in units(s)],{0,1<<s}|{3<<i for i in range(0,s,2)})


def grouped(r,m,negative=False):
    n = (m+2)*r
    T = []
    for j in range(r):
        Y = units(n)[2*r+j*m:2*r+(j+1)*m]
        a,b = bits(3<<(2*j))
        for y in Y:
            T += [{y|a}^({a} if negative and y==Y[0] else set()),{y|b}]
        T.extend({z|w} for z,w in combinations(Y,2))
    q = {0}|{3<<(2*i) for i in range(r)}
    F = mixed(T,q) if len(T)%2==0 else [T[0]]+mixed(T[1:],q)
    def shear(x):
        for j in range(r):
            if (x>>(2*r+j*m)&((1<<m)-1)).bit_count()%2:
                x ^= 3<<(2*j)
        return x
    return [pullback(n,f,shear) for f in F]


def audit(n,F,log):
    """Check all solutions and the full degree-two space after each restriction."""
    Y = answers(n,F)
    counts = []
    for step in log:
        assert step[1]==n
        R = low(n,F)
        tests = terms(n,2)
        evaluation = basis(sum((x&t==t)<<j for j,t in enumerate(tests)) for x in Y)
        assert all(not evaluate(f,x) for x in Y for f in R)
        assert len(R)+len(evaluation)==len(tests)
        counts.append((len(Y),len(R)))
        if step[0]=="terminal":
            return counts
        assert step[0] in {"basis","translated"}
        v,linear,c = step[-3:]
        h = set(bits(linear))^({0} if c else set())
        assert (v&linear).bit_count()%2
        image = {x^v if evaluate(h,x) else x for x in Y}
        assert image=={x for x in Y if not evaluate(h,x)}
        n,F,lift = restrict(n,R,[h])
        Y = answers(n,F)
        assert set(map(lift,Y))==image
    raise AssertionError("missing last test")


def tiny():
    for r,seed in [(3,12),(4,8)]:
        n = 2*r+1
        F = linear_chart(n,isolated(r),seed)
        Y = answers(n,F)
        C = set(allmoves(n,Y))
        R = low(n,F)
        assert len(C)==len(Y)-1 and len({h for v,h in C})==1
        assert not set(public(n,R))
        assert before(n,F)[0]==pairs(n,F)[0]=="outside" and patterns(n,F)[0] is None
        st,x,log = solve(n,F)
        assert st=="verified" and x in Y
        print("isolated",n,len(C),list({h for v,h in C}),len(list(candidates(n,R))),
              audit(n,F,log),x)
        for sign in (0,1):
            rows,mark = encode(n,F,sign,seed,preserve=True)
            k,G,_,_,free = acquire(rows)
            assert k==n and not free
            status,word,trace = read(rows)
            assert status=="verified"
            print("signed",len(rows),sign,word[mark],before(n,G)[0],patterns(n,G)[0])
    inactive = [{0,3,12,48}]+[{z|x} for z in (64,128) for x in units(6)]
    assert len(answers(8,inactive))==28 and solve(8,inactive)[2][0]==("affine",8,2)
    controls()


def sizes():
    for r,m in [(j,1) for j in range(3,8)]+[(3,2),(4,2),(4,4)]:
        n = r*(m+2)
        F = grouped(r,m)
        prior = before(n,F)
        assert prior[0]=="outside" and patterns(n,F)[0] is None
        if m>1:
            assert solve(n,F,resolve=False)[0]=="outside"
        st,x,log = solve(n,F)
        assert st=="verified" and len(log)==r*m+1
        count = ((m+4)**r-(m+2)**r)//2
        print("groups",r,m,count,x,prior[2][-1],[z[0] for z in log],flush=True)
        if n<=16:
            exact = audit(n,F,log)
            assert exact[0][0]==count
            print("point and relation counts",exact)
        assert solve(n,grouped(r,m,True))[0]=="empty"


def signed(sign,negative):
    n = 16
    rows,mark = encode(n,grouped(4,2,negative),sign,7,preserve=True)
    k,F,expand,_,free = acquire(rows)
    assert n==k and not free
    status,word,log = read(rows)
    if negative:
        assert status=="empty" and not answers(n,F)
        print("negative",len(rows),sign,log)
        return
    assert before(n,F)[0]==pairs(n,F)[0]==solve(n,F,resolve=False)[0]=="outside"
    assert patterns(n,F)[0] is None
    assert status=="verified" and len(log)==9
    st,b,_ = solve(n,F)
    assert expand(b)==word and st==status
    base,q,mask = split(n,F)
    bypass = filtered(n,base,q)[0]
    print("signed groups",len(rows),len(word),sign,b,mark,word[mark],
          [a[6] for a in log[:-1]],"earlier filter",mask,bypass,flush=True)
    S = Selector(word,rows,sign)
    offset = 2*len(word)
    assert S.variables[offset:offset+2]==bytes((1-sign,sign))
    probe(Field(S.Q),S)
    return S.variables[offset+1]


if __name__=="__main__":
    tiny()
    sizes()
    for a in (0,1):
        signed(a,True)
    calls(packet(),[signed(a,False) for a in (0,1)])
