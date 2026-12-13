"""Read unordered measured pairs with canonical bundle numbering at a signed guard.

The native SAT templates and the pinned frame are implicit. The receiver gets
N, distinct measured names with RHS bits and the two tap addresses. No old
clauses, service order or program is supplied to it.
"""
from collections import Counter
from fractions import Fraction
from itertools import product
from types import SimpleNamespace

import numpy as np

from check_component_branches_of_the_signed_prism_guard import (
    ComponentPair, branch_measure, truth)
from linear_positive_triples_on_a_programmable_prism import Program
from packed_names_for_both_paths_on_the_six_regular_guard import (
    CheckBundles, actual_program, all_pivots_true, data, first_code)
from packed_numbered_prism_three_cycle_inputs import COLD_CELL, grid_weight
from paying_for_unbalanced_branches_of_a_signed_prism_guard import (
    CombinedExtension, CombinedPair)


def cell(j=0):
    return tuple(tuple((9*j+3*l+i+1)*(-1 if sum(w)%3 else 1) for l,i in enumerate(w))
                 for w in product(range(3),repeat=3))


def fano(switched):
    lines=sorted({tuple(sorted((x,y,x^y))) for x in range(1,8) for y in range(x+1,8)})
    return tuple(tuple(sign*(-v if switched and v==1 and c==(1,2,3) else v)
                       for v in c) for c in lines for sign in (1,-1))


def measurements(program):
    job = program.prism()
    n = 19*len(job.prism)
    site,phase = job.probe
    left,right,target = np.array(job.checks,dtype=np.int32).T
    obs = np.zeros((30*len(left)+14,3),dtype=np.int32)
    lanes = n+1+np.arange(30)
    obs[:-14,0] = (30*left[:,None]+lanes).ravel()
    obs[:-14,1] = (30*right[:,None]+lanes).ravel()
    obs[:-14:30,2] = target
    obs[-14:,0] = 30*site+lanes[:28:2]
    obs[-14:,1] = obs[-14:,0]+1
    obs[-14,2] = phase
    return n,obs,(n+30*site+29,n+30*site+30)


def ordered(pairs):
    oriented = pairs.copy()
    oriented[:,:2].sort(axis=1)
    return oriented[oriented[:,0].argsort(kind="stable")]


def receive(n,obs,tap):
    # v source bits have two old edges each. Service rows follow them.
    v,tail = divmod(len(obs)-74,120)
    if tail or v<=0 or v%9 or not n or n%76:
        raise ValueError("wrong size")
    a,b = obs[:,:2].T
    if (a.min()<=n or b.min()<=n or a.max()>31*n or b.max()>31*n
            or not n<min(tap)<=max(tap)<=31*n):
        raise ValueError("address outside the free bundles")
    def edge(x):
        return ((x-n-1)//30 - n//19)//12
    # The third partition has one source congruent to zero mod 3 per row,
    # using zero-based source ordinals. Read it from the first measured lane.
    part = obs[((a-n-1)%30==0)&((b-n-1)%30==0)]
    low = edge(part[:,:2].min(axis=1))
    high = edge(part[:,:2].max(axis=1))
    src = (low-3)//2
    dest = high-(3+2*v+2*v//3)
    mask = (src>=0)&(src<v)&(src%3==0)&(dest>=0)&(dest<v//3)
    if not np.array_equal(np.sort(dest[mask]),np.arange(v//3)):
        raise ValueError("missing or repeated source in a final service")
    nxt = np.empty(v//3,dtype=np.int32)
    nxt[dest[mask]] = src[mask]//3
    probe = (edge(min(tap))-3)//2
    if probe not in (0,3):
        raise ValueError("wrong marker edge")
    g = Program(tuple(map(int,nxt)),probe==0)
    if not g.advances(3):
        raise ValueError("not a three-cycle program")
    size,expected,output = measurements(g)
    if (size!=n or sorted(tap)!=sorted(output)
            or not np.array_equal(ordered(obs),ordered(expected))):
        raise ValueError("literal measurement mismatch")
    return g


def verify(n,rows,inv,expected):
    program = actual_program(n,rows,inv)
    size,obs,tap = measurements(program)
    rng = np.random.default_rng(7929+int(inv))
    rng.shuffle(obs)
    obs[::2,:2] = obs[::2,1::-1].copy()
    decoded = receive(size,obs,tap[::-1])
    assert decoded==program
    if n==7 and inv and not expected:
        obs[0,2] ^= 1
        try:
            receive(size,obs,tap)
        except ValueError as err:
            assert "literal measurement" in str(err)
        else:
            raise AssertionError("a single wrong RHS was not detected")
        obs[0,2] ^= 1
    rec = data(SimpleNamespace(program=decoded))
    try:
        ComponentPair(rec)
    except ValueError as err:
        assert "no balanced variable" in str(err)
    else:
        raise AssertionError("earlier half rule unexpectedly succeeded")
    pair = CombinedPair(rec)
    assert isinstance(pair.other,CombinedExtension)
    assert pair.g.clauses==tuple(tuple(sorted(c,key=abs)) for c in rows)
    words = list(pair.other.inputs())
    assert len(words)==expected and len(set(words))==expected
    assert {sum(b<<i for i,b in enumerate(w)) for w in words}==truth(n,rows,0)
    selected = first_code(rec,pair.g,words)
    assert selected[1:]==list(pair.selected())
    assert len(set(selected))==1+expected
    packing = CheckBundles(decoded)
    reports = Counter(packing.verify(sel,i>0) for i,sel in enumerate(selected))
    assert reports==Counter({(0,0):1,(0,1):expected})
    # The short coin tests q against a threshold. Substitute a rigorous
    # upper bound for that test only. Do not use this substitute in a race.
    assert 0<grid_weight(COLD_CELL)<Fraction(1,128)
    tail_bits = 7*(2*size+31)
    rec.law = SimpleNamespace(N=size,q=Fraction(1,1<<tail_bits))
    coin = pair.short_coin()
    gap = abs(coin.probability()-Fraction(expected,expected+1))
    assert gap+Fraction(1,1<<(tail_bits-size))<=coin.error<Fraction(1,4)
    print("variables, inversion, labels, branch baseline, new cost, named taps, coin",
          n,inv,len(rec.triples),branch_measure(rec),pair.other.stats,reports,
          coin.bits,float(coin.probability()),flush=True)


if __name__=="__main__":
    all_pivots_true()
    for n,rows,count in ((7,fano(False),0),(7,fano(True),10),(9,cell(),42)):
        for inv in (False,True):
            verify(n,rows,inv,count)
