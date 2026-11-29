"""Direct scores of both directed interactions, local parity prices, and linked inputs."""

from collections import Counter
from fractions import Fraction
from itertools import combinations,product
from random import Random

from pricing_reused_hard_rows_on_the_untouched_regular_host import loss, one_even_block
from strict_improvement_from_one_even_matching_block import matching_pass


BLOCKS = [(1,2,3),(4,5,6)]
SAT = [(1,2,4),(-1,2,-5),(1,-2,6),(-1,-3,6),(-2,-3,-6),
       (-4,-5,1),(-4,5,2),(4,5,3)]
POSITIVE_OPTIMUM = [(-1,-2,-4),(1,-2,-5),(-1,2,6),(1,3,-4),(1,-3,-5),
                    (-1,-3,-6),(2,3,-4),(-2,-3,5),(2,-3,6),(-4,5,1),
                    (4,5,2),(4,6,-1),(-4,-6,2),(4,-6,3),(5,-6,1),(-5,6,-2)]


def words(n):
    return (dict(enumerate(w,1)) for w in product(range(2),repeat=n))


def local_inequalities():
    possible = set()
    tested = 0
    for A in product(range(-9,10),repeat=3):
        if sum(A)%2:
            continue
        deltas = [2*int(not any(w))+sum(t*(1-2*b) for t,b in zip(A,w))
                  for w in product(range(2),repeat=3) if sum(w)%2==0]
        if min(deltas)>=0:
            possible.add(A)
        tested += 1
    assert possible=={(0,0,0),(-1,-1,0),(-1,0,-1),(0,-1,-1)}
    return tested


def verify_variances():
    tested = 0
    odd = [w for w in words(7) if all(sum(w[v] for v in B)%2 for B in BLOCKS)]
    for mult in product((-1,0,1),repeat=7):
        # A constant shift accounts for rewriting a signed indicator as a signed bit.
        A = [sum(t*w[j] for j,t in enumerate(mult,1)) for w in odd]
        avg = Fraction(sum(A),len(A))
        assert Fraction(sum(x*x for x in A),len(A))-avg**2==Fraction(sum(bool(t) for t in mult),4)
        tested += 1
    return tested


def directed_cases():
    scores = changed = 0
    for paid,minimum in ((SAT,0),(POSITIVE_OPTIMUM,1)):
        rows = BLOCKS+paid
        truth = [(w,loss(rows,w)) for w in words(6)]
        assert min(c for w,c in truth)==minimum
        for B,C in ((BLOCKS[0],BLOCKS[1]),(BLOCKS[1],BLOCKS[0])):
            direct = [r for r in paid if sum(abs(v) in B for v in r)==2]
            assert {abs(v) for r in direct for v in r if abs(v) in C}==set(C)
            odd = [w for w,c in truth if sum(w[v] for v in B)%2 and sum(w[v] for v in C)%2]
            mixed = [sum(loss(direct,w)*(-1)**(w[b]+w[c]) for w in odd) for b in B for c in C]
            assert any(mixed)
            for w,cost in truth:
                if sum(w[v] for v in B)%2 or sum(w[v] for v in C)%2!=1:
                    continue
                A = Counter()
                for r in direct:
                    outside, = (v for v in r if abs(v) in C)
                    if w[abs(outside)]==int(outside<0):
                        l, = set(B)-{abs(v) for v in r}
                        A[l] += (-1)**sum(v<0 for v in r if v!=outside)
                twice = 2*int(not any(w[v] for v in B))+sum(A[v]*(1-2*w[v]) for v in B)
                assert 2*cost==len(paid)//4+twice
                changed += 1
        # Restore the positive retained row after each even site gauge.
        for g in words(6):
            if any(sum(g[v] for v in B)%2 for B in BLOCKS):
                continue
            signed = BLOCKS+[tuple(v*(-1)**g[abs(v)] for v in r) for r in paid]
            direct = [(w,loss(signed,w)) for w in words(6)]
            mean,k,w = matching_pass(signed,(0,1))
            val = [v for x,v in direct if all(sum(x[u] for u in B)%2 for B in BLOCKS)]
            assert min(val)==max(val)==mean and k==1 and loss(signed,w)<=mean-1
            old,restricted,other = one_even_block(signed,(0,1))
            assert not restricted and old==mean and loss(signed,other)<=loss(signed,w)
            scores += len(direct)
    return scores,changed


def linked_units(k):
    """Six-site positive-optimum units on a ring joined by flat eight-row tables."""
    rows = []
    free = []
    witness = {}
    for i in range(k):
        base = 9*i
        free.extend((len(rows),len(rows)+1))
        rows.extend(tuple((1 if v>0 else -1)*(base+abs(v)) for v in r)
                    for r in BLOCKS+POSITIVE_OPTIMUM)
        witness.update((base+j,b) for j,b in enumerate((1,1,0,0,0,1,1,1,0),1))
    odd = [p for p in product(range(2),repeat=3) if sum(p)%2]
    for i in range(k):
        d = [9*i+j for j in (7,8,9)]
        neighbors = [9*i+1,9*i+5,9*((i+1)%k)+3,9*((i+1)%k)+4]
        free.append(len(rows))
        rows.append(tuple(d))
        for p,u in zip(odd,neighbors):
            a,b,c = [v*(-1)**bit for v,bit in zip(d,p)]
            left_active = (witness[d[0]],witness[d[1]])==p[:2]
            right_active = (witness[d[0]],witness[d[2]])==(p[0],p[2])
            assert not(left_active and right_active)
            # At the displayed witness satisfy whichever of the two exterior literals is needed.
            left = u*(1 if witness[u] else -1)
            if right_active:
                left = -left
            rows.extend(((a,b,left),(a,c,-left)))
    return rows,free,witness


def connected_cases():
    out = []
    for k in (2,5,19,64):
        rows,free,optimal = linked_units(k)
        assert len(rows)==27*k and loss(rows,optimal)==k
        assert len({frozenset(map(abs,row)) for row in rows})==len(rows)
        mean,changed,w = matching_pass(rows,free)
        assert mean==3*k and loss(rows,w)<=mean-changed and changed>=1
        degree = max(Counter(abs(v) for row in rows for v in row).values())
        assert changed>=Fraction(24*k,12*degree*(1+9*degree**2))
        out.append((len(rows),k,changed,loss(rows,w)))
    return out


def nonflat_cases():
    rng = Random(762501)
    blocks = [(1,2,3),(4,5,6),(7,8,9)]
    scopes = [s for s in combinations(range(1,10),3) if s not in blocks]
    for _ in range(128):
        paid = [tuple(v*rng.choice((-1,1)) for v in scope) for scope in rng.sample(scopes,14)]
        rows = blocks+paid
        mean,k,w = matching_pass(rows,range(3))
        assert mean==Fraction(14,8) and not k and loss(rows,w)<mean
    return 128


if __name__=="__main__":
    print("even price tables",local_inequalities())
    print("signed exterior variance identities",verify_variances())
    print("directed signed scores and single-even identities",directed_cases())
    print("connected rows, optimum, changed blocks, actual loss",connected_cases())
    print("nonflat signed controls",nonflat_cases())
