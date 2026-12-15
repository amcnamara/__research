"""Complex report phases from original signed triples, one target per group.

This small replay certificate uses coordinate optimization followed by a
spectral dual check in EACH conditional table. No convergence claim is
needed. The note supplies the separate polynomial approximation bound.
"""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from math import prod, sqrt
from random import Random
import networkx as nx
import numpy as np

from preparing_a_signed_witness_from_the_failure_pattern_alone import (
    contract, direct, emit, false, indexed, recover, report, clock,
)


def cell_law(edges, random):
    """Each ordered edge gives the two reports from one control address."""
    left, right = (set(x) for x in zip(*edges))
    assert len(left & right) <= 1
    names = sorted(left | right)
    tags = {x:i for i,x in enumerate(names)}
    m = len(names)
    adj = np.zeros((m,m))
    for u,v in edges:
        if u != v:
            a,b = tags[u],tags[v]
            adj[a,b] += 1
            adj[b,a] += 1
    K = (np.diag(adj.sum(axis=0))-adj)/(4*len(edges))
    # Independent check of the rank reduction on complex unit work.
    work = random.normal(size=(m,7)) + 1j*random.normal(size=(m,7))
    work /= np.linalg.norm(work,axis=1,keepdims=True)
    joint = next(iter(left & right),None)
    axis = work[tags[joint]] if joint is not None else np.eye(7)[0]
    c = (work @ axis.conj()).real
    signs = np.array([(x in left)-(x in right) for x in names])
    phase = c + 1j*signs*np.sqrt(np.maximum(0,1-c*c))
    if joint is not None:
        phase[tags[joint]] = 1
    for u,v in edges:
        a,b = tags[u],tags[v]
        assert (phase[a].conjugate()*phase[b]).real <= np.vdot(work[a],work[b]).real + 1e-12
    # Optimize the vector objective on this table and check by a diagonal
    # dual. The fixed background with both target values identical is legal.
    phase = np.where(signs,1j*signs,1+0j)
    for it in range(5000):
        for i in np.flatnonzero(signs):
            q = adj[i] @ phase
            if abs(q)>1e-15:
                phase[i] = -q/abs(q)
        diag = (phase.conj()*(K@phase)).real
        if (np.max(abs(K@phase-diag*phase)) < 1e-12 and
            np.linalg.eigvalsh(np.diag(diag)-K)[0] >= -1e-12):
            break
    else:
        raise ArithmeticError((edges,phase))
    assert max(abs(abs(phase)-1)) < 1e-12
    assert np.min(diag)>=-1e-12
    assert abs(np.vdot(phase,K@phase)-diag.sum())<1e-12
    return dict(zip(names,phase)),diag.sum(),len(left & right)


def spectral_control():
    # Non-product joint work. An impossible minus label contributes zero
    # even after conditioning the other two cells. A strictly more than
    # half cell is charged by the constant functional, not a tilt below 1.
    cases = [[(0,0)]*2,
             [(0,0),(0,2),(1,0),(1,2)] + [(0,0)]*4,
             [(1,0),(0,2),(1,2),(1,0)]]
    rng = np.random.default_rng(296)
    op,primal,cap = np.array(1.),np.array(1.),1.
    supports = [1]
    tables = []
    for edges in cases:
        f,high,_ = cell_law(edges,rng)
        m = len(f)
        plus = np.zeros((m,m))
        minus = plus.copy()
        for u,v in edges:
            a,b = np.eye(m)[[u,v]]
            plus += np.outer(a+b,a+b)/(4*len(edges))
            minus += np.outer(a-b,a-b)/(4*len(edges))
        assert abs(plus.trace()+minus.trace()-1)<1e-12
        assert np.allclose(plus+minus,np.diag((plus+minus).diagonal()))
        t = sqrt((1-high)/high) if 0<high<.5 else 1.
        if high==0:
            assert not np.any(minus)
        cap *= 1+(t-1)*high
        op = np.kron(op,plus+t*minus)
        primal = np.kron(primal,np.array([f[i] for i in range(m)]))
        tables.append((plus,minus))
        supports.append(m)
    assert abs(np.vdot(primal,op@primal)-cap)<1e-12
    for _ in range(50):
        v = rng.normal(size=(prod(supports),5)) + 1j*rng.normal(size=(prod(supports),5))
        v /= np.linalg.norm(v,axis=1,keepdims=True)
        assert np.vdot(v,op@v).real<=cap+1e-12
        weights = []
        for x,y,z in product(range(2),repeat=3):
            a,b,c = (tab[i] for tab,i in zip(tables,(x,y,z)))
            prob = np.vdot(v,np.kron(a,np.kron(b,c))@v).real
            assert x==0 or prob==0
            weights.append(prob)
        assert abs(sum(weights)-1)<1e-12
    print('joint',prod(supports),cap,'50 complex tables, vanishing label included')


def boundary():
    """Bhardwaj and Narayanan, Thm 4.1, diluted below half.

    This arbitrary oracle has no signed single-site realization.
    """
    edges = [(i,(i+1)%5) for i in range(5)]+[(i,5) for i in range(5)]
    edges += [(5,5)]*22
    g = nx.Graph(edges)
    g.remove_edges_from(list(nx.selfloop_edges(g)))
    for i in g:
        h=g.copy()
        h.remove_node(i)
        assert not nx.is_bipartite(h)
    gold = (1+sqrt(5))/2
    a = 1/(gold+2)
    theta = 4*np.pi*np.arange(5)/5
    s = sqrt(1-a*a)
    v = np.vstack([np.array([s*np.cos(theta),s*np.sin(theta),-a*np.ones(5)]).T,
                   np.array([0,0,1])])
    assert np.linalg.matrix_rank(v)==3
    score = sum(np.linalg.norm(v[i]-v[j])**2 for i,j in edges)/(4*len(edges))
    assert abs(score-(23+4*gold)/128)<1e-12 and score<.5
    print('abstract wheel only',score)


def analytic(a,b):
    """Unconditional maximum for two independent lists at these monitors."""
    u,v = F(3,4)**a,F(3,4)**b
    z = max(abs(2*u-1),min(1,u*(1-v)/v))
    dot = v*(z*z+2*u-1)/(2*u)-(1-v)*z
    return F(3,8)*(1-dot)+F(1,4)*(1-u*v)


def printed(spec,sign):
    core = emit(4,sign)
    solved,_ = recover(core)
    clauses = [c for c in core if all(abs(x) in solved for x in c)]
    assert len(clauses)==65
    names = set(solved)
    hi = max(names)
    for pos,neg in spec:
        assert pos>=1
        a,b,l = hi+1,hi+2,hi+3
        stop = l+2*(pos+neg)
        names.update(range(hi+1,stop+1))
        for x,y in ((-1,1),(1,-1),(-1,-1)):
            clauses.extend([(x*a,y*b,v) for v in (-1,1)])
        for i in range(pos+neg):
            x,y = l+2*i+1,l+2*i+2
            clauses.extend([(a,b,-x),(a,b,-y)])
            clauses.append((x,y,l) if i<pos else (-x,y,-l))
        hi = stop
    r = Random(91399+len(names))
    perm = sorted(names-{1})
    r.shuffle(perm)
    code = {1:1,**{n:j*r.choice([-1,1]) for j,n in enumerate(perm,2)}}
    r.shuffle(clauses)
    assert len(perm)+1==len(names)
    return tuple(tuple(code[abs(x)]*(1 if x>0 else -1) for x in r.sample(c,3))
                 for c in clauses)

def parsed(rows):
    test = nx.Graph()
    for col in rows:
        test.add_edges_from((abs(i),abs(j)) for i,j in product(col,repeat=2)
                            if 1 not in (abs(i),abs(j)))
    core = []
    for group in nx.connected_components(test):
        local = [c for c in rows if set(map(abs,c))&group]
        monitor = [c for c in local if 1 in map(abs,c)]
        if len(monitor)!=6:
            core.append(group)
            continue
        guards = set(map(abs,monitor[0]))-{1}
        assert len(guards)==2 and all(set(map(abs,c))==guards|{1} for c in monitor)
        links = [c for c in local if c not in monitor and guards.issubset(set(map(abs,c)))]
        seen = set(abs(x) for c in links for x in c)
        target, = group-seen
        checks = [c for c in local if target in map(abs,c)]
        controls = sorted(seen)
        assert len(checks)+len(links)+len(monitor)==len(local) and checks
        assert not any(1 in map(abs,c) for c in links+checks)
        assert len(controls)==len(group)-1
        yield target,controls,monitor,links,checks
    assert len(core)==1 and len(core[0])==19


def profiles(attachment,word,rows,sign,rng):
    l,ctrl,monitor,links,checks = attachment
    k = len(ctrl)
    tape = indexed([l]+ctrl+[1],monitor+links+checks)
    tables,raw = defaultdict(list),[]
    for u in range(1<<k):
        pair = []
        for bit in (0,1):
            x = bit+2*u
            normal = []
            for j in range(2):
                r = report(x+(j<<(k+1)),tape)
                # Pool all failures of a monitor into a single reported bit.
                normal.append(((r>>6),bool(r&63)))
            assert normal[0]==normal[1]
            mask,hit = normal[0]
            back = hit,mask%(1<<len(links))
            pair.append((back,mask>>len(links)))
        assert pair[0][0]==pair[1][0]
        tables[back].append(tuple(y for b,y in pair))
        raw.append(pair)
    table = {}
    total,shared = 0.,0
    for back,edges in tables.items():
        f,maximum,empty = cell_law(edges,rng)
        total += len(edges)*maximum/(1<<k)
        shared += empty
        for label,val in f.items():
            table[back,label] = np.angle(val)
    assert shared>0
    pos = sum((l in c)==bool(word[l]) for c in checks)
    exact = analytic(pos,len(checks)-pos)
    assert abs(total-exact)<1e-11
    angles = np.array([[table[r] for r in pair] for pair in raw])
    def state(s):
        waves = np.exp(1j*s*angles)
        return np.stack((waves[:,0]+waves[:,1],waves[:,0]-waves[:,1]))/(2*sqrt(1<<k))
    assert abs(np.linalg.norm(state(1)[1])**2-total)<1e-11
    lo,hi = 0.,1.
    if total>.5:
        for _ in range(60):
            mid = (lo+hi)/2
            if np.linalg.norm(state(mid)[1])**2>.5:
                hi = mid
            else:
                lo = mid
    psi = state(hi)
    q = min(.5,total)
    assert abs(np.linalg.norm(psi[1])**2-q)<1e-11
    verified,_ = contract(psi,[l],ctrl,word,rows,sign)
    ans = .5+sqrt(q*(1-q))
    assert abs(verified-ans)<1e-11
    print('local',k,len(tables),len(table),exact,round(hi,12),round(verified,12))
    return l,q,ans


def signed(sign):
    rows = printed(((1,0),(1,1),(2,1),(2,2)),sign)
    word = direct(rows,sign)
    rng = np.random.default_rng(12)
    data = sorted(profiles(g,word,rows,sign,rng) for g in parsed(rows))
    assert len(data)==4 and len(word)==52 and len(rows)==119
    assert abs(sorted(q for _,q,_ in data)[0]-.25)<1e-12
    assert abs(sorted(q for _,q,_ in data)[-2]-509/1024)<1e-12
    target = [l for l,_,_ in data]
    amplitudes = np.ones(1)
    for l,q,_ in data:
        a,b = sqrt(1-q),sqrt(q)
        pair = np.array([a+b,a-b])/sqrt(2)
        amplitudes = np.kron(pair[::1-2*word[l]],amplitudes)
    actual = []
    for x in range(len(amplitudes)):
        trial = word | {l:(x>>j)&1 for j,l in enumerate(target)}
        actual.append(all(any(not false(t,trial) for t in row) for row in rows))
    assert sum(actual)==1
    rate = sum(amplitudes[actual]**2)
    assert abs(rate-prod(a for _,_,a in data))<1e-10
    assert clock(amplitudes,np.array(actual)&(word[1]!=sign),4)==0.
    print('signed',len(word),len(rows),sign,rate,clock(amplitudes,np.array(actual),4))


if __name__=='__main__':
    spectral_control()
    boundary()
    for s in range(2):
        signed(s)
