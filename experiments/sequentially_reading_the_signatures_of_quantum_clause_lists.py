"""Read the observable signatures of legal short lists at complete three-copy clause questions."""

from functools import cache
from itertools import combinations, product
from math import sqrt

from repairing_disagreement_of_short_sat_lists import decode_conflicting


def pack_atom(y):
    mask=0
    for k,(a,b,c) in enumerate(product(range(3),repeat=3)):
        bits=((y>>a)&1) | (((y>>(3+b))&1)<<1) | (((y>>(6+c))&1)<<2)
        mask |= 1 << (8*k+bits)
    return mask


ATOM_SIGNATURES=tuple(pack_atom(y) for y in range(512))


def signature(labels):
    mask=0
    for y in labels:
        mask ^= ATOM_SIGNATURES[y]
    return mask


@cache
def local_lookup(forbidden):
    return {s:y for y,s in enumerate(ATOM_SIGNATURES)
            if all((y>>(3*j))&7 != bad for j,bad in enumerate(forbidden))}


@cache
def representative(forbidden, sig):
    """Recover a legal one- or three-element realization using at most a quadratic local search."""
    table=local_lookup(forbidden)
    if sig in table:
        return (table[sig],)
    for (v,a),(w,b) in combinations(table.items(),2):
        c=table.get(sig^v^w)
        if c is not None and b<c:
            return a,b,c
    raise ValueError("the measured signature has no locally valid short realization")


def read_table(clauses, measure, rng):
    """The stateful measure(q) applies the reader's coarse Lüders measurement to its current register."""
    order=list(product(range(len(clauses)),repeat=3))
    rng.shuffle(order)
    bad=tuple(sum((v<0)<<j for j,v in enumerate(row)) for row in clauses)
    answers={}
    for q in order:
        sig=measure(q)
        answers[q]=representative(tuple(bad[r] for r in q),sig)
    word,stats=decode_conflicting(clauses,answers)
    return word,answers,stats


def coarse_step(state, unitary, basis_signatures, rng):
    """Finite state-vector test of applying a circuit, reading only the signature, and uncomputing."""
    import numpy as np
    amplitudes=unitary @ state
    weights=np.sum(np.abs(amplitudes)**2,axis=1)
    outcome=int(rng.choice(len(weights),p=weights/weights.sum()))
    sig=basis_signatures[outcome]
    keep=np.asarray([value==sig for value in basis_signatures],dtype=bool)
    amplitudes[~keep]=0
    return sig,unitary.conj().T @ (amplitudes / sqrt(float(weights[keep].sum())))


def read_singleton_line(clauses, measure_row, rng):
    """Measure just the first clause's three bits along one random line of singleton questions."""
    from collections import Counter

    m=len(clauses)
    second,third=rng.randrange(m),rng.randrange(m)
    first=list(range(m))
    rng.shuffle(first)
    votes=Counter()
    for r in first:
        local=measure_row((r,second,third))
        if not any(((local>>i)&1)==(v>0) for i,v in enumerate(clauses[r])):
            raise ValueError("a singleton circuit produced a false local clause")
        for i,lit in enumerate(clauses[r]):
            votes[abs(lit)]+=1 if local&(1<<i) else -1
    return {v:int(a>0) for v,a in votes.items()}
