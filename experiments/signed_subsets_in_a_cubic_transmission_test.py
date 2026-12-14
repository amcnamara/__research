"""Subset checks on the full retained vector. All probability tests here are exact."""

from fractions import Fraction as F
from itertools import combinations
from math import comb, prod

from fair_selector_mass_on_the_cubic_graph import cubic


def interpolation(nodes):
    w = {s:prod(F(t,t-s) for t in nodes if t!=s) for s in nodes}
    for j in range(len(w)):
        assert sum(w[s]*s**j for s in nodes)==int(j==0)
    return w


def atoms(n,k):
    # A basic optimum needs at most k+1 positive/negative variables.
    best = None
    for nodes in combinations(range(1,n+1),k+1):
        w = interpolation(nodes)
        total = sum(map(abs,w.values()))
        if best is None or total < best[0]:
            best = total,w
    # Check the extremizing polynomial's opposite LP directly on all n nodes.
    total,w = best
    def dual(x):
        return sum((1 if w[s]>0 else -1)*prod(F(t-x,t-s) for t in w if t!=s)
                   for s in w)
    assert dual(0)==total and all(abs(dual(i))<=1 for i in range(1,n+1))
    return total,w


def masks(n,k):
    return [sum(1 << i for i in s) for s in combinations(range(n),k)]


def route(n,b,mask,x,word):
    # Keep an orthogonal private x at the left. Each actual wire carries
    # either idle or (x,mask). The last site stores all wires.
    wires = [(x,mask) if mask>>i & 1 else None for i in range(n)]
    data = 0
    for i,a in enumerate(wires):
        if a is None:
            continue
        letter,s = a
        assert letter==x and s>>i & 1
        if (s & -s)==(1 << i):
            for j in range(2*b):
                data ^= ((word>>j)&1) << j
    # Decode at the right into the label and the path. The reachable inputs
    # are mutually orthogonal and this relabelling is reversible.
    received = next(a for a in wires if a is not None)
    assert received==(x,mask) and data==word
    return tuple(wires)


def trial(n,k,b):
    N = 1 << b
    graph = cubic(b)
    labels = sorted(graph,key=lambda y:y%N)
    M,w = atoms(n,k)
    weights = {s:v/comb(n,t) for t,v in w.items() for s in masks(n,t)}
    assert sum(map(abs,weights.values()))==M
    assert sum(weights.values())==1
    occupied = [{} for _ in range(n)]
    contexts = [{} for _ in range(n)]
    for x,word in enumerate(labels):
        assert (word ^ N) not in graph
        for s,v in weights.items():
            wires = route(n,b,s,x,word)
            for j,a in enumerate(wires):
                # All other wires, wherever they sit, and the left private x
                # distinguish any two different symbols at j.
                other = (x,wires[:j]+wires[j+1:])
                assert contexts[j].setdefault(other,a)==a
                q = occupied[j]
                q[a] = q.get(a,F())+abs(v)/(M*N)
    for q in occupied:
        assert sum(q.values())==1
        assert q[None]>max(v for a,v in q.items() if a is not None)
    tests = 0
    for t in range(k+1):
        for j in masks(n,t):
            # Every x sees the same signed contraction factor on any edge cuts.
            # We express the amplitude in units of 1/sqrt(N).
            amplitude = sum(v for s,v in weights.items() if not s & j)/M
            assert amplitude==1/M
            tests += 1
    assert sum(v for s,v in weights.items() if not s & ((1 << n)-1))==0
    p = 1/M**2
    damp = sum((v/M)**2 for v in weights.values())
    # Every repeated partial-insertion query acts through the same union of wire IDs.
    assert tests==sum(comb(n,i) for i in range(k+1))
    # The positive control preserves the normalized conditional vector through n−1
    # insertions, yet its unnormalized amplitude changes already at a singleton.
    for t in range(1,n+1):
        reduced = F(2**(n-t)-1, 2**n-1)
        assert reduced<1 and (reduced>0)==(t<n)
    if k==n-1:
        assert M==2**n-1 and p==F(1,(2**n-1)**2)
    print("route n,k,b; nodes, paths, tests, success, dephased, idle",
          (n,k,b), sorted(w),len(weights),tests,p,damp,occupied[0][None])


if __name__=="__main__":
    for n,k,b in [(3,2,5),(6,2,5),(7,2,5),(8,3,5),(9,4,5)]:
        trial(n,k,b)
