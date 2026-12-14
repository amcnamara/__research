"""Check public selection and compare alternative readers on the same raw systems."""

from itertools import combinations

from choosing_an_affine_retraction_of_mixed_public_equations import (
    acquire,affine_fold,bits,candidates,degree,evaluate,low,read,restrict,solve,units)
from growing_product_conditions_with_a_hidden_free_choice import encode,linear_chart,mixed
from pinning_maximal_classes_of_affinely_hidden_binary_clauses import decide
from receiving_every_projected_mask_on_the_signed_clauses import words
from recovering_public_patterns_for_hidden_trigger_products import (
    polars,solve as previous)
from testing_public_signed_triples_without_a_complete_border import polar


def system(s,*,clique=True,negative=False):
    """The matched negative forbids x_i=1 unless y_i is selected."""
    X = units(s)
    Y = [x<<s for x in X]
    T = [{x|y}^({x} if negative else set()) for x,y in zip(X,Y)]
    if clique:
        T += [{y|z} for y,z in combinations(Y,2)]
    return mixed(T,{0}|{3<<i for i in range(0,s,2)})


def number(s,clique=True):
    if clique:
        return ((1<<(s-1))-(1<<(s//2-1))
                +s*((1<<(s-2))-(1<<(s//2-1))))
    return (9**(s//2)-7**(s//2))//2


def replay(n,F,trace):
    """Independently test the chosen maps on all parent words in small cases."""
    Y = set(words(n,F))
    counts = [len(Y)]
    for step in trace:
        if step[0]=="terminal":
            assert step[1]==n and step[2]==1
            return counts
        _,k,size,tried,v,linear,c = step
        assert k==n and (linear&v).bit_count()%2
        h = set(bits(linear))^({0} if c else set())
        R = low(n,F)
        assert len(R)==size
        assert not any(evaluate(f,x) for f in R for x in Y)
        for index,d in enumerate(candidates(n,R),1):
            if index==tried:
                assert d==v
                break
            assert affine_fold(n,R,d) is None
        else:
            raise AssertionError("missing candidate")
        image = {x^v if evaluate(h,x) else x for x in Y}
        assert image=={x for x in Y if not evaluate(h,x)}
        n,F,lift = restrict(n,R,[h])
        Y = set(words(n,F))
        assert set(map(lift,Y))==image
        counts.append(len(Y))
    raise AssertionError("no terminal")


def small():
    assert solve(0,[])[1]==0 and solve(1,[{0}])[0]=="empty"
    assert solve(2,[{3}],last=0)[0]=="verified"
    for s,target in [(6,57),(8,98),(10,1182)]:
        n = 2*s
        F = linear_chart(n,system(s,clique=False),37)
        assert previous(n,F)[0] is None
        st,x,tr = solve(n,F)
        assert (st,x,len(tr))==("verified",target,s+1)
        print("matching",s,number(s,False),x,sum(z[3] for z in tr[:-1]))
        if s==6:
            counts = replay(n,F,tr)
            assert counts[0]==193 and counts[-1]==28
            print("full fibers",counts)
    # Regression only. Both old controls always vanish.
    E = [{0,3,12,48}]+[{z|x} for z in (64,128) for x in units(6)]
    assert len(words(8,E))==28
    st,x,tr = solve(8,E)
    assert st=="verified" and x<64 and tr==[("affine",8,2),("terminal",6,1)]
    assert previous(8,E)[0] is None
    print("inactive",28,x,tr)


def controls():
    from check_a_fixed_prime_host_on_both_public_signs import all_corners
    all_corners()
    triples = [(0,1,2),(0,3,4),(1,5,6),(2,7,8)]
    base = [{(1<<a)|(1<<b)} for row in triples for a,b in combinations(row,2)]
    Y = set(words(9,base))
    def odd(x,row):
        return sum(x>>i&1 for i in row)%2
    accepted = {x for x in Y if all(odd(x,row) for row in triples)}
    assert len(accepted)==12
    for row in triples:
        # The inner triple is not a valid first fold. The outer triples are.
        viable = [v for v in range(512) if odd(v,row) and
                  all(odd(x,row) or x^v in Y for x in Y)]
        print("odd",row,len(viable))
        assert bool(viable)==(row!=triples[0])
        assert len(viable)==(0 if row==triples[0] else 2)
    # A constant bound on added pins is part of the earlier result.
    assert all(sum(x>>i&1 for i in row)==1 for x in accepted for row in triples)


def signed(s,seed,sign,negative):
    n = 2*s
    F = linear_chart(n,system(s,negative=negative),seed)
    rows,mark = encode(n,F,sign,seed,preserve=True)
    k,E,expand,gates,free = acquire(rows)
    assert n==k and not free and len(E)==len(F)
    assert min(map(polar,E))>=s
    st,word,tr = read(rows)
    print("signed",n,sign,negative,len(rows),gates,len(E),st,flush=True)
    if negative:
        assert word is None and st=="empty" and tr==[("contradiction",n)]
        return rows,mark,None
    assert st=="verified" and all(
        any(word[abs(j)]==int(j>0) for j in row) for row in rows)
    assert tr[0][1:3]==(n,len(E))
    assert [r[1] for r in tr]==list(range(n,s-1,-1))
    assert all(r[0]=="retract" for r in tr[:-1]) and tr[-1]==("terminal",s,1)
    assert decide(n,E)[0]=="outside"
    old,log = previous(n,E)
    assert old is None and all(r[2] in {"outside","impossible"} for r in log["trials"])
    rejected = sum(r[2]=="impossible" for r in log["trials"])
    # Credit the separate method which exposes this special filter.
    from separating_one_mixed_quadratic_by_polar_minors import split
    from filtering_a_hidden_binary_system_by_one_more_quadratic import filtered
    T,q,mask = split(n,E)
    alt,_ = filtered(n,T,q)
    assert alt is not None and mask==(1<<len(E))-1
    assert not any(evaluate(f,alt) for f in E)
    print("old trials, impossible branches, new trials, words, source mark, separate filter",
          len(log["trials"]),rejected,[r[3] for r in tr[:-1]],number(s),word[mark],alt,flush=True)
    if s==8 and not sign:
        counts = replay(n,E,tr)
        assert counts[0]==number(s)
        print("clique fibers",counts)
    return rows,mark,word


def matched():
    for s in (8,12):
        seed = 37
        A,B = [linear_chart(2*s,system(s,negative=b),seed) for b in (False,True)]
        assert list(polars(2*s,A))==list(polars(2*s,B))
        assert A!=B and len(low(2*s,A))==len(A)
        assert all(degree(f)==2 for f in low(2*s,A))
        for sign in (0,1):
            for bad in (False,True):
                signed(s,seed,sign,bad)


if __name__=="__main__":
    small()
    controls()
    matched()
