"""Check the incident-list proof over Z, before mapping to any given field."""
from collections import Counter

ONE = {():1}


def plus(*summands):
    out = Counter()
    for p in summands:
        out.update(p)
    return {t:c for t,c in out.items() if c}


def neg(p):
    return {t:-c for t,c in p.items()}


def comp(p):
    return plus(ONE,neg(p))


def mul(*factors):
    p = ONE
    for f in factors:
        a = Counter()
        for t,c in p.items():
            for s,b in f.items():
                a[tuple(sorted(t+s))] += b*c
        p = {t:c for t,c in a.items() if c}
    return p


def error(bits):
    return comp(plus(*(mul(*(x if i==j else comp(x) for i,x in enumerate(bits)))
                       for j in range(len(bits)))))


def pair_terms(p,cap):
    for term,c in p.items():
        assert len(term)<=cap and len(set(term))>=2 and c
    return len(p)


def check(d):
    xs = [{(i,):1} for i in range(d)]
    e = mul(*(comp(x) for x in xs))
    v = comp(plus(*xs))
    # At a pigeon the missing-choice axiom e is available.
    left = pair_terms(plus(error(xs),neg(e)),d)
    linear = pair_terms(plus(v,neg(e)),d)
    # 1 - [x*x + (1-x)*(1-x)] = -2*(x*x-x).
    b = plus(*(plus(mul(x,x),neg(x)) for x in xs))
    right = pair_terms(plus(error(xs+[v]),b,b),d+1)
    field = pair_terms(plus(mul(v,v),neg(v),neg(b)),2)
    assert not comp(plus(*xs,v))
    return left,linear,right,field


if __name__=='__main__':
    for d in range(5):
        print(d,check(d))
