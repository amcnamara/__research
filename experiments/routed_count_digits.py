"""Check logarithmic-precision ternary layering, fifth-power lifts and hard later digits."""

from itertools import combinations, product
from math import prod

from modular_ground_counts import fourth_root_sum


def spin_dp(vertices, edges, domains, unary, modulus):
    factors = [((v,), {(x,): unary[v](x) for x in domains[v]}) for v in vertices]
    factors += [((a,b), {(x,y):1-3*(x!=y) for x in domains[a] for y in domains[b]}) for a,b in edges]
    active = set(vertices)
    while active:
        def boundary(v):
            return {i for bag,_ in factors if v in bag for i in bag if i!=v}
        v = min(active, key=lambda x:(len(boundary(x)),x))
        outer = tuple(sorted(boundary(v)))
        selected = [(b,d) for b,d in factors if v in b]
        factors = [(b,d) for b,d in factors if v not in b]
        table = {}
        for vals in product(*(domains[i] for i in outer)):
            assign = dict(zip(outer,vals))
            total = 0
            for x in domains[v]:
                assign[v] = x
                total += prod(t[tuple(assign[i] for i in b)] for b,t in selected)
            table[vals] = total % modulus
        factors.append((outer,table))
        active.remove(v)
    return prod(t[()] for _,t in factors) % modulus


def ternary_layers(n, edges, pins, layers, k):
    modulus = 3**k
    degree = [sum(v in e for e in edges) for v in range(n)]
    unary = [lambda x,d=d: (-1)**(x*d) for d in degree]
    domains = [(pins[v],) if v in pins else (0,1) for v in range(n)]
    # Unused colors are permitted; retaining them checks the full inclusion-exclusion.
    L = 2*k-1
    answer = 0
    for removed in range(1,1<<L):
        erased = {v for v in range(n) if removed >> (layers[v]%L) & 1}
        scale = prod(sum(unary[v](x) for x in domains[v]) for v in erased)
        if scale:
            keep = [e for e in edges if not erased.intersection(e)]
            weight = spin_dp(set(range(n))-erased,keep,domains,unary,modulus)
            answer += (-1)**(removed.bit_count()+1) * weight * scale
    return answer % modulus


def fifth_expansion(n, edges, pins, k):
    mod = 5**k
    root = 2
    for j in range(1,k):
        root = next(v for t in range(5) if ((v:=root+t*5**j)**2+1) % 5**(j+1)==0)
    small = (2*pow(root,-1,mod)-1) % mod
    total = 0
    for size in range(k):
        for chosen in combinations(edges,size):
            adj = [[] for _ in range(n)]
            for a,b in chosen:
                adj[a].append(b)
                adj[b].append(a)
            seen, origin, basis = set(), 0, []
            for v in range(n):
                if v in seen:
                    continue
                todo, phase = [v], {v:0}
                while todo:
                    i = todo.pop()
                    for j in adj[i]:
                        if j not in phase:
                            phase[j] = 1-phase[i]
                            todo.append(j)
                seen.update(phase)
                if any(phase[i]==phase[j] for i in phase for j in adj[i]):
                    break
                required = {phase[i]^pins[i] for i in phase if i in pins}
                if len(required)>1:
                    break
                if not required:
                    basis.append(sum(1 << i for i in phase))
                orientation = next(iter(required),0)
                origin |= sum((x^orientation)<<i for i,x in phase.items())
            else:
                def cut(s):
                    return sum(((s>>a)^(s>>b))&1 for a,b in edges) % 4
                const = cut(origin)
                def q(s):
                    return (cut(s^origin)-const)%4
                total += small**size * fourth_root_sum(basis,q,mod,root,const)
    return total%mod


def switch(p,s,j,target):
    h=next(t for t in range(2*p) if (t+s)%2 and (t+s-2*target)%p==0)
    return (p-1)**j+(p-1)**(h+s-j)


def later_digits():
    formulas = [[(0,1,2)],[(0,1,2),(0,1,3)],list(combinations(range(4),3))]
    checks = 0
    for p in (3,5):
        table=[]
        for j in range(4):
            x = [1]*j+[0]*(3-j)
            raw = switch(p,3,j,0)*prod(switch(p,2,sum(pair),2) for pair in combinations(x,2))
            assert raw % p**4 == 0 and raw//p**4 % p == int(j==1)*32%p
            table.append(raw)
        for F in formulas:
            n=max(max(c) for c in F)+1
            words=list(product(range(2),repeat=n))
            occupancies = [[sum(w[i] for i in c) for c in F] for w in words]
            sat=sum(all(j==1 for j in js) for js in occupancies)
            total=sum(prod(table[j] for j in js) for js in occupancies)
            assert total % p**(4*len(F))==0 and total//p**(4*len(F)) % p == (32**len(F)*sat)%p
            checks+=1
    return checks


if __name__ == '__main__':
    n=9
    edges=[(i,i+3) for i in range(6)]+[(i,i+1) for i in range(8) if i%3<2]
    layers=[0,0,0,0,1,0,0,0,0]
    cases=0
    for sites in [(),(0,),(4,8),(0,4,7)]:
        for vals in product((0,1),repeat=len(sites)):
            pins=dict(zip(sites,vals))
            exact=sum(2**sum(z[a]!=z[b] for a,b in edges)
                      for z in product(range(2),repeat=n) if all(z[i]==x for i,x in pins.items()))
            for k in range(1,4):
                assert ternary_layers(n,edges,pins,layers,k)==exact%3**k
                assert fifth_expansion(n,edges,pins,k)==exact%5**k
                cases+=1
    print("pinned graph comparisons at prime-power precision",cases)
    print("complete deep-digit formula controls",later_digits())
