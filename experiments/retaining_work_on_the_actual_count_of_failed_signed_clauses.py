"""A single count of actual failed clauses carries a strict work advantage.

The public input consists only of signed triples and query site 1.  The
unshuffled rows below are a reproducible fixture, not used by the reader.
All tests use 1-based names, little-endian words, and unweighted counts.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import sqrt
from random import Random

import networkx as nx
import numpy as np

from preparing_a_verified_witness_from_the_signed_public_input import H, clock

BASE = (
    (1,4,-5), (1,2,-4), (2,-4,5), (3,-4,5), (2,-4,-5),
    (2,-3,6), (1,-3,4), (2,-3,4), (-3,4,5), (-3,-4,6),
    (1,-2,4), (-2,4,5), (1,-2,-5), (-1,2,5), (-1,4,-5),
    (-1,3,-4), (-1,-3,-5), (-1,-2,4), (-1,-2,-4),
    (6,-1,7), (6,-2,7), (6,-3,7), (6,3,-7),
    (-6,1,2), (-6,-1,2), (-6,1,-2), (-6,-1,-2),
)
# Central counts i,j, third count k. The three weights are ij, ik, jk.
TRIANGLES = ((2,3,1,1,1,1),(2,4,5,1,1,5),(3,4,6,4,3,6))
MAX_MINUS = F(777,2560)
DEFICIT = F(1,230400)

THREE = (
    (2,-5,6), (2,4,-5), (1,3,-4), (1,-4,-5), (1,2,-3),
    (2,-3,-5), (1,-2,5), (-2,3,5), (-2,-5,6), (-2,-4,5),
    (-2,-4,-5), (-2,-3,4), (-1,2,3), (-1,2,-4), (-1,-4,-5),
    (-1,-3,4), (-1,-2,-5), (-7,6,1), (-7,6,-2), (-7,6,-3),
    (-6,1,2), (-6,-1,2), (-6,1,-2), (-6,-1,-2),
)
THREE_TRIANGLES = ((2,3,1,3,4,4),(2,4,5,2,3,3),(3,4,6,1,1,6))


def emit(sign,pads=0,*,three=False):
    """Optional padding is irrelevant to the seven-site strict separation."""
    prng = Random(8642+pads)
    rows = list(THREE if three else BASE)
    for z in range(8,8+pads):
        pairs = prng.sample(list(combinations(range(1,7),2)),8)
        for i,j in pairs:
            rows.extend((-z,i*a,j*b) for a,b in product((-1,1),repeat=2))
    raw = [*range(1,7),*range(8,8+pads)]
    prng.shuffle(raw)
    names = {7:1-2*sign,**{x:v*prng.choice((-1,1)) for v,x in enumerate(raw,2)}}
    prng.shuffle(rows)
    return tuple(tuple(names[abs(v)]*(1 if v>0 else -1)
                       for v in prng.sample(row,3)) for row in rows)


def failures(rows,x):
    return tuple(j for j,row in enumerate(rows) if
                 all((x>>(abs(v)-1))&1 == int(v<0) for v in row))


def public(rows):
    assert len({tuple(sorted(c)) for c in rows})==len(rows)
    assert all(len(set(map(abs,c)))==len(c)==3 for c in rows)
    graph = nx.Graph()
    for row in rows:
        graph.add_edges_from(combinations(map(abs,row),2))
    assert nx.is_connected(graph)
    assert sorted(graph)==list(range(1,len(graph)+1))
    signs = Counter(j for row in rows for j in row)
    pads = {i: int(signs[i]>0) for i in graph if i!=1 and min(signs[-i],signs[i])==0}
    three = sorted([signs[1],signs[-1]])==[0,3]
    assert three or sorted([signs[1],signs[-1]])==[1,3]
    assert 1 not in pads
    keep = [1]+sorted(set(graph)-set(pads)-{1})
    assert len(keep)==7
    for i,bit in pads.items():
        present = [c for c in rows if i in map(abs,c)]
        assert len(present)==32
        others = [tuple(sorted((v for v in c if abs(v)!=i),key=abs)) for c in present]
        assert all(abs(j) in keep[1:] for pair in others for j in pair)
        assert set(Counter(tuple(map(abs,p)) for p in others).values())=={4}
        assert sum(signs[v] for v in [i,-i])==signs[i*(2*bit-1)]==32
    basis = {j:k for k,j in enumerate(keep,1)}
    core = [tuple(basis[abs(v)]*(1 if v>0 else -1) for v in row)
            for row in rows if all(abs(v) in basis for v in row)]
    assert len(core)==(24 if three else 27)
    def lift(x,errs=()):
        return (sum(((x>>k)&1)<<(i-1) for k,i in enumerate(keep))
                +sum((w^(i in errs))<<(i-1) for i,w in pads.items()))
    reports = [failures(core,x) for x in range(128)]
    w, = (x for x,r in enumerate(reports) if not r)
    assert not failures(rows,lift(w))
    counts = [len(r) for r in reports]
    assert set(counts)==set(range(7))
    actual = Counter(tuple(sorted(counts[j:j+2])) for j in range(0,128,2))
    expected = Counter({(0,1):1,(1,1):2,(2,2):11,(3,3):13,(4,4):10,(5,5):4})
    if three:
        expected = Counter({(0,1):1,(1,1):3,(2,2):12,(3,3):10,(4,4):10,(5,5):1})
    for i,j,k,d,a,b in (THREE_TRIANGLES if three else TRIANGLES):
        for x,y,t in ((i,j,d),(i,k,a),(j,k,b)):
            expected[tuple(sorted((x,y)))]+=t
    assert actual==expected
    # Read actual full rows with every padding choice at small size.
    if len(pads)<=3:
        changes = [frozenset(xs) for n in range(len(pads)+1)
                   for xs in combinations(pads,n)]
    else:
        names = list(pads)
        changes = [(),set(names[1::3]),set(names)]
    count_to_state = certificate(three=three)
    state = []
    for x in range(128):
        chosen = None
        for err in changes:
            tested = failures(rows,lift(x,err))
            assert len(tested)==counts[x]+8*len(err)
            # The first operation is indexed by the ordinary full count.
            v = count_to_state[len(tested)%8]
            if chosen is not None:
                assert np.array_equal(v,chosen)
            chosen = v
        state.append(chosen)
    return w,counts,reports,lift,np.array(state)


def certificate(*,three=False):
    vec = {}
    cost = -F(1)  # pendant
    diagram = THREE_TRIANGLES if three else TRIANGLES
    for i,j,k,d,a,b in diagram:
        x = (F(a*b,d*d)-F(a,b)-F(b,a))/2
        assert -1<x<1
        m = F(a*b,d)
        coeff = 2*m*d*d/(a+b+m)**2
        if three:
            assert coeff >= F(12,169)
        else:
            assert coeff == {1:F(2,9),5:F(10,121),6:F(64,81)}[k]
        cost += d*x-m
        vec[i,j] = x
    x,y,z = vec.values()
    det = 1+2*x*y*z-x*x-y*y-z*z
    if three:
        assert det==F(5015,5184)
        assert (28-cost)/128==F(45,128)
        assert F(12,169)*F(3,8)**2/128==F(27,346112)
        assert F(27,346112)*F(38,128)>F(1,44000)
    else:
        assert det==F(1271,6400)
        assert (24-cost)/128==MAX_MINUS
        assert DEFICIT*(1-2*MAX_MINUS)>F(1,600000)
    basis = np.zeros((7,3))
    basis[2] = [1.,0.,0.]
    basis[3] = [x,sqrt(1-x*x),0.]
    basis[4] = [y,(z-x*y)/basis[3,1],0.]
    basis[4,2] = sqrt(1-basis[4]@basis[4])
    for i,j,k,d,a,b in diagram:
        basis[k] = -(a*basis[i]+b*basis[j])/(a*b/d)
    basis[0] = -basis[1]
    assert np.max(abs(np.linalg.norm(basis,axis=1)-1))<1e-13
    return np.stack([basis[:,0]+1j*basis[:,1],basis[:,2]],axis=1)

def raw_phases(reports):
    g = nx.Graph()
    g.add_nodes_from(reports)
    for j in range(0,128,2):
        if reports[j]!=reports[j+1]:
            g.add_edge(reports[j],reports[j+1])
    assert nx.is_bipartite(g)
    color = nx.bipartite.color(g)
    return np.array([((-1)**color[k],0) for k in reports],dtype=complex)


def success(p):
    return .5+sqrt(p*(1-p))


def column(v):
    a,b=v
    return np.array([[a,-b.conjugate()],[b,a.conjugate()]],dtype=complex)


def attempt(states,w,rows,lift):
    """Check all local inverse blocks, aggregate probabilities and the clock."""
    assert states.shape==(128,2)
    U = np.array(list(map(column,states)))
    inv = U.conj().transpose(0,2,1)
    assert np.max(abs(U@inv-np.eye(2)))<1e-12
    # 64 controls x 2 physical target bits x 2 work values
    start = np.zeros((128,2),dtype=complex)
    start[:,0] = 1/sqrt(128)
    after = np.einsum('abc,ac->ab',U,start)
    def had(v):
        return np.einsum('bc,acd->abd',H,v.reshape(64,2,2)).reshape(128,2)
    before = had(after)
    mixed = np.zeros_like(before)
    blocks = []
    for bit in (0,1):
        psi = before[bit::2].reshape(-1)
        length = np.linalg.norm(psi)
        goal = np.zeros_like(psi)
        goal[2*(w//2)] = 1
        overlap = np.vdot(goal,psi)
        phase = overlap/abs(overlap) if abs(overlap)>0 else 1.
        v = psi/length+phase*goal
        ref = np.eye(len(v))-2*np.outer(v,v.conj())/np.vdot(v,v)
        factor = (-1)**(1+bit*(w&1))*phase.conjugate()
        block = factor*ref
        assert np.max(abs(block.conj().T@block-np.eye(len(v))))<1e-12
        new = block@psi
        assert np.linalg.norm(new-length*((-1)**(bit*(w&1)))*goal)<1e-12
        blocks.append(block)
        mixed[bit::2] = new.reshape(-1,2)
    out = had(mixed)
    recovered = had(out)
    for bit in (0,1):
        recovered[bit::2] = (blocks[bit].conj().T@recovered[bit::2].reshape(-1)).reshape(-1,2)
    clean = np.einsum('abc,ac->ab',inv,had(recovered))
    assert np.linalg.norm(clean-start)<1e-12
    # The separate plus-to-answer transformation on padding is a product
    # of signed Hadamards. The lift writes its only nonzero outcome.
    passed = np.array([not failures(rows,lift(x)) for x in range(128)])
    assert passed.sum()==1 and passed[w]
    answer = np.linalg.norm(out[passed])**2
    q = np.linalg.norm(before[1::2])**2
    assert abs(answer-success(q))<1e-12
    assert np.linalg.norm(out[:,1])<1e-12 and np.linalg.norm(out.imag)<1e-12
    live = clock(out[:,0].real,passed,4)
    dead = clock(out[:,0].real,passed & (np.arange(128)%2!=w%2),4)
    assert dead==0
    return q,answer,live


def checked(sign,pads,*,three=False):
    rows = emit(sign,pads,three=three)
    w,counts,reports,lift,qubit = public(rows)
    assert w%2==sign
    # All 128 first maps are addressed by the count, never the chosen word.
    q,p,live = attempt(qubit,w,rows,lift)
    opt = F(45,128) if three else MAX_MINUS
    deficit = F(27,346112) if three else DEFICIT
    assert abs(q-float(opt))<1e-12
    fullq,full,_ = attempt(raw_phases(reports),w,rows,lift)
    assert abs(fullq-(7/16 if three else .5))<1e-12
    assert abs(full-success(fullq))<1e-12
    for k in (1,2):
        aq,_,_ = attempt(np.array([((1j)**(k*u),0) for u in counts]),w,rows,lift)
        assert aq<float(opt-deficit)+1e-12
        if k==1:
            control=aq
    print('signed',7+pads,len(rows),sign,round(q,12),round(p,12),round(live,12),
          'full',round(full,12),'fourth-root minus',round(control,12))


if __name__=='__main__':
    print('core count cap',float(MAX_MINUS-DEFICIT),
          'verified',success(MAX_MINUS-DEFICIT))
    cap = F(45,128)-F(27,346112)
    print('three-row count cap',float(cap),'verified',success(cap))
    for n in (0,1,3,128):
        for s in (0,1):
            checked(s,n)
            checked(s,n,three=True)
