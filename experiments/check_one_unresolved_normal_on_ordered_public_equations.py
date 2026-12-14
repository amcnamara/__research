"""Nest three levels of guards. The solver receives only scrambled signed triples."""

from random import Random

from check_all_affine_moves_against_the_public_directions import answers
from check_public_translations_after_resolving_flag_values import (
    acquire,basis,bits,controls,encode,filtered,low,
    pairs,patterns,restrict,solve as simultaneous,split,terms,units)
from choosing_a_public_normal_before_solving_for_the_translation import (
    normals,read,solve)
from choosing_an_affine_retraction_of_mixed_public_equations import evaluate
from exposing_private_odd_blocks_from_mixed_quadratics import solve as blocks
from reading_switch_witnesses_at_the_actual_public_address_rows import Field,Selector,probe
from repairing_private_pairs_on_a_common_quadratic_space import mixed
from returning_one_public_word_after_retracting_dependent_products import calls,packet


def knot(d=0,s=2,r=3,h=4):
    rng=Random(d)
    n=3*s+2*r+h+1
    P=units(n)
    z=P[-1]; A=P[-h-1:-1]; C=P[2*(s+r):2*(s+r)+s]
    q={0}|{3<<(2*j) for j in range(s+r)}
    T=[{P[2*i]|c} for i,c in enumerate(C)] + [{z|c} for c in C+P[:2*s]]
    def form(a,c):
        f={a|p for p in P[2*s:2*s+2*r] if rng.randrange(2)}
        if rng.randrange(2):f.add(a)
        if c:f^={a|p for p in C}
        return f
    for a in A:
        T+=[{z|a}^form(z,False),form(a,True)]
    return n,[q]+T


def counts(n,F,log):
    Y = answers(n,F)
    trajectory = []
    for step in log:
        assert step[1]==n
        R = low(n,F)
        tests = terms(n,2)
        rows = basis(sum((x&t==t)<<j for j,t in enumerate(tests)) for x in Y)
        assert len(rows)+len(R)==len(tests)
        trajectory.append((len(Y),len(R)))
        if step[0]=="terminal":
            return trajectory
        assert step[0] in {"basis","translated","normal"}
        lin,c = step[-2:]
        h = set(bits(lin))^({0} if c else set())
        child = {x for x in Y if not evaluate(h,x)}
        active = Y-child
        assert active and child
        if step[0]=="normal":
            assert step[2]==1
            # Exhaustive check only, after returning the word.
            a = min(active)
            directions = {x^a for x in child if all(t^x^a in child for t in active)}
            assert directions
            print("active and valid shifts",len(active),len(directions))
        else:
            v = step[-3]
            assert all(x^v in child for x in active)
        n,F,lift = restrict(n,R,[h])
        Y = answers(n,F)
        assert set(map(lift,Y))==child
    raise AssertionError("no terminal")


def prior(n,F):
    return (simultaneous(n,F)[0],patterns(n,F)[0],pairs(n,F)[0],blocks(n,F)[0])


def receive(n,F,active_comparison=True):
    status,x,work,trace = solve(n,F)
    assert status=="verified" and trace[0][:3]==("normal",n,1)
    assert work==len(trace)
    R = low(n,F)
    labels = normals(n,R)
    assert len(labels)==1
    g = set(labels[0])
    assert prior(n,F)==("outside",None,"outside","outside")
    T,q,mask = split(n,F)
    assert filtered(n,T,q)[0] is None
    k,G,_ = restrict(n,R,[g^{0}])
    other = prior(k,G)
    if active_comparison:
        assert other==("outside",None,"outside","outside")
    print("normal",n,x,work,trace[0],mask,"active receivers",other,flush=True)
    if n<=17:
        print("point and relation counts",counts(n,F,trace),flush=True)
    return x


def signed(sign,bad=False):
    n,F = knot(8,2,3,4)
    if bad:
        F += [{3<<(2*j)} for j in range(5)]
    X = mixed(n,F,37)
    rows,mark = encode(n,X,sign,13,preserve=True)
    k,G,expand,gates,free = acquire(rows)
    assert k==n and not free
    status,word,work,_ = read(rows)
    if bad:
        assert status=="empty" and work==1 and {0} in low(n,G)
        print("contradiction",sign,len(rows),gates,flush=True)
        return
    assert status=="verified"
    assert word==expand(receive(n,G))
    s = Selector(word,rows,sign)
    offset = 2*len(word)
    assert s.variables[offset:offset+2]==bytes((1-sign,sign))
    print("signed",sign,len(rows),gates,len(word),mark,word[mark],work,flush=True)
    probe(Field(s.Q),s)
    return s.variables[offset+1]


if __name__=="__main__":
    controls()
    for p in [(70,2,3,3),(8,2,3,4),(62,3,3,4)]:
        n,F = knot(*p)
        receive(n,mixed(n,F,37))
    for sign in (0,1):
        signed(sign,True)
    forced = [signed(sign) for sign in (0,1)]
    calls(packet(),forced)
