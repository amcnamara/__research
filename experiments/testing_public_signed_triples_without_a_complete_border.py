"""Acquire a nonsplit two-dimensional action from proper signed rows only."""

from itertools import product
from random import Random

from acquiring_a_partial_multiplication_space_from_signed_triples import acquire,solve
from checking_left_and_right_actions_before_monomial_completion import (
    evaluate,invariant,operators,product_term,right,wedge)
from closed_public_products_below_the_last_degree import indexbits,insert


def component(h,t):
    yield from wedge()
    p,q = {1,8},{4,16}
    for j in range(5,5+t):
        yield product_term(p,1<<j)
        yield product_term(q,1<<j)
    for i in range(h):
        c = [1<<(5+t+3*i+j) for j in range(3)]
        yield set(c)^p^{0}
        for j,z in enumerate(c):
            yield product_term(p,z)
            yield product_term(q,z)^(q if j==0 else set())
            for y in c[:j]:
                yield {y+z}
            for u in range(i):   # Complete-graph control
                yield {z+(1<<(5+t+3*u+j))}


def polar(f):
    rows = {}
    for x in f:
        if x.bit_count()==2:
            i,j = indexbits(x)
            rows[i] = rows.get(i,0)^(1<<j)
            rows[j] = rows.get(j,0)^(1<<i)
    span = {}
    for y in rows.values():
        insert(span,y)
    return len(span)


def prohibited(a,condition):
    for b in product((0,1),repeat=3):
        if condition(b):
            yield tuple(-x if v else x for x,v in zip(a,b))


def signed(h,t,sign,seed):
    return encode(5+t+3*h,component(h,t),sign,seed)


def encode(n,system,sign,seed,*,preserve=False,with_primary=False):
    rng = Random(seed)
    rows = list(prohibited([1,2,3],any))
    number = n+3
    gates = {}
    def route(f):
        nonlocal number
        terms = set()
        for x in sorted(f):
            if not x:
                terms ^= {0}
            elif x.bit_count()==1:
                terms ^= {3+x.bit_length()}
            else:
                if x not in gates:
                    i,j = [4+k for k in indexbits(x)]
                    a,b = rng.choice((-i,i)),rng.choice((-j,j))
                    number += 1
                    gates[x] = {number}^({i} if b<0 else set())^(
                        {j} if a<0 else set())^({0} if a<0 and b<0 else set())
                    rows.extend([(number,-a,-b),(-number,a,1),(-number,b,1)])
                terms ^= gates[x]
        return terms
    # Select a basis, then obscure individual equations by invertible additions.
    polys = list(system)
    columns = {x:i for i,x in enumerate(sorted(set.union(*polys)))}
    span = {}
    selected = [f for f in polys if insert(span,sum(1<<columns[x] for x in f)) is not None]
    for i,f in enumerate(selected):
        if preserve:
            if len([x for x in f if x.bit_count()==2])<4:
                raise ValueError('short equation')
            continue
        for _ in range(50):
            g = rng.choice(selected)
            if g is not f:
                f ^= g
            if polar(f)>=4 and len([x for x in f if x.bit_count()==2])>=4:
                break
        else:
            raise ValueError("could not mix low-rank equation")
    for f in selected:
        terms = route(f)
        names = sorted(terms-{0})
        rng.shuffle(names)
        while len(names)>3:
            number += 1
            triple = names.pop(),names.pop(),number
            rows.extend(prohibited(triple,lambda b:sum(b)%2))
            names.append(number)
        rows.extend(prohibited(names,lambda b:sum(b)%2!=(0 in terms)))

    labels = list(range(1,number+1))
    rng.shuffle(labels)
    key = {i:v*rng.choice((-1,1)) for i,v in enumerate(labels,1)}
    key[4] = abs(key[4])*(1 if sign else -1)
    out = [tuple(rng.sample([key[abs(i)]*(1 if i>0 else -1) for i in row],3))
           for row in rows]
    rng.shuffle(out)
    if with_primary:
        # For printing a supplied affine slice in the signed input names.
        return out,abs(key[4]),[key[4+i] for i in range(n)]
    return out,abs(key[4])


def physical():
    from reading_switch_witnesses_at_the_actual_public_address_rows import (
        Field, Selector, antecedents, packet, probe, recover, short_print)
    tiny = packet()
    for sign in (0,1):
        rows,held = signed(4,2,sign,341+sign)
        assert recover(rows)[0]=="outside"
        antecedents(rows)
        answers,_ = solve(rows)
        probe(Field(1<<38),Selector(answers[0],rows,sign))
        short_print(tiny,sign,answers[0][held])
        print("actual shortened endpoints",270336,306240+2*sign)


def run():
    for h,t in [(0,4),(3,3),(4,2),(4,8)]:
        for sign in (0,1):
            rows,held = signed(h,t,sign,341+sign)
            n,eqs,expand,gates,free = acquire(rows)
            a,report = solve(rows)
            assert len(a)==1 and a[0][held]==sign
            W,M = invariant(*operators(n,2,eqs))
            fake, = right(W,M)
            assert len(W)==2 and any(evaluate(f,fake) for f in eqs)
            assert min(map(polar,eqs))>=4
            assert not free
            print(h,t,sign,len(rows),len(a[0]),n,len(eqs),gates,
                  report["prior"],report["basis"],len(W),len(a),held)


if __name__=="__main__":
    run()
    physical()
