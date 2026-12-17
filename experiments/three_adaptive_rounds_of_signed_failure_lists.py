"""Check three nested shells and a four-offset quotient on actual signed clauses."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations,product
from math import prod
from random import Random

from inactive_literal_stars_on_repeated_address_shifts import pin


def build(raw,n):
    slots,lookup,groups = [],{},[]
    for i in range(1,n+1):
        used = [(j,k) for j,c in enumerate(raw) for k,z in enumerate(c) if abs(z)==i]
        lo = len(slots)
        for t in range(max(2,len(used)+len(used)%2)):
            j = len(slots)
            b = t%2
            slots.extend([(i,b)]*4)
            if t<len(used):
                lookup[used[t]] = (2*j+7)*(-1 if b else 1)
        groups.append((lo,len(slots)))
    clauses = [tuple(lookup[j,k]*(1 if x>0 else -1) for k,x in enumerate(c))
               for j,c in enumerate(raw)]
    def signed(a):
        return a*(-1 if slots[(a-1)//2][1] else 1)
    count = len(slots)
    zero = 2*count+1
    leaves = []
    middle = []
    for lo,hi in groups:
        for a in range(2*lo+1,2*hi+1):
            b = a+1 if a<2*hi else 2*lo+1
            if a%2:
                middle.append((len(clauses),zero))
            clauses.extend([(-signed(a),signed(b),zero),(-zero,zero+1,zero+2),
                            (-zero-1,zero+3,zero+66),(-zero-2,zero+129,zero+192)])
            leaves.extend(zero+3+63*t for t in range(4))
            zero += 255
    assert zero-1==512*count
    return slots,clauses,leaves,middle


def tree(rows,leaves,centers):
    incidence = defaultdict(set)
    edges = set()
    for k,c in enumerate(rows):
        for i in c:
            incidence[abs(i)].add(k)
        for x,y in combinations(map(abs,c),2):
            pair = tuple(sorted((x,y)))
            assert pair not in edges and x!=y
            edges.add(pair)
    # Distinct private Steiner blocks. Only their roots occur outside.
    leaf_set = set(leaves)
    for s in leaves:
        assert len(incidence[s])==1
        assert all(i not in incidence for i in range(s+1,s+63))
    assert all(2<=len(es)<=3 for i,es in incidence.items() if i not in leaf_set)
    seen = set()
    shells = []
    for i in centers:
        ball,chosen = {i}, set()
        layer = {i}
        layers = []
        for depth in (1,2,3):
            links = []
            children = set()
            for parent in sorted(layer):
                assert parent not in leaf_set
                for e in sorted(incidence[parent]-chosen):
                    c = rows[e]
                    x, = (u for u in c if abs(u)==parent)
                    a,b = (u for u in c if abs(u)!=parent)
                    assert {abs(a),abs(b)}.isdisjoint(ball|children)
                    children.update((abs(a),abs(b)))
                    chosen.add(e)
                    links.append((x,a,b))
            assert len(links)==2**depth
            layers.append(links)
            layer = children
            ball |= children
        assert len(ball)==29 and seen.isdisjoint(ball)
        seen |= ball
        shells.append(layers)
    print('disjoint rooted trees',len(centers),len(seen))
    return shells


def conditional(shell):
    # By translating every probe the first offset can be set to zero.
    names = [abs(shell[0][0][0])] + [abs(u) for r in shell for e in r for u in e[1:]]
    def reduced(e):
        return sum(1<<names.index(abs(x)) for x in e), sum(1<<names.index(-x) for x in e if x<0)
    core,second,_ = [[reduced(e) for e in es] for es in shell]
    assert all(x<32 for x,_ in core)
    assert all(x<8192 for x,_ in second)
    p1 = F(3,4)**8
    def clear(x,ee):
        return all((x&m)!=f for m,f in ee)
    first_safe = [clear(x,core) for x in range(32)]
    second_safe = [clear(x,second) for x in range(8192)]
    d = F(sum(first_safe[x%32] and second_safe[x] for x in range(8192)),8192)
    p1 *= d
    core_mask = [m & ~1 for m,_ in core]
    shell_ok = []
    for y in range(256):
        count = sum(all(((x<<5) & (m & ~31)) not in
                        {(f ^ (s<<5)) & (m & ~31) for s in (0,y)} for m,f in second)
                    for x in range(256))
        assert count==prod(2+int(((y>>(2*i))&3)==0) for i in range(4))
        shell_ok.append(count)
    p2, p3 = {}, {}
    for v in range(32):
        e = F(sum(first_safe[x] and first_safe[x^v] for x in range(32)),32)
        for w in range(32):
            allowed = sum(all((x&m) not in {(f^s)&m for s in (0,v,w)}
                              for m,(_,f) in zip(core_mask,core)) for x in range(32))
            p3[v,w] = F(allowed,32)/e
        for y,count in enumerate(shell_ok):
            p2[v,y] = F(count,256)*e/d
    tv = [p1 * min(p2[v,y] for y in range(256))*min(p3[v,w] for w in range(32))
          for v in range(32)]
    target = F(6561,16777216)
    assert min(tv)==target
    assert all(0<t<=1 for t in (*p2.values(),*p3.values(),p1))
    return d,p1,min(tv),max(tv)


def check():
    truth = (0,1,1,0)
    raw = [tuple(-i if x else i for i,x in enumerate(bits,1))
           for bits in product((0,1),repeat=3) if bits!=truth[1:]]
    # Seven signed clauses with the one allowed assignment.
    slots,rows,leaves,middle = build(raw,3)
    length = len(slots)
    n = 512*length
    X = [0]*(n+1)
    for j,(i,b) in enumerate(slots):
        X[2*j+1] = X[2*j+2] = truth[i]^b
    centers = [2*j+1 for j in range(1,length,4)]
    active = [a for a in centers if X[a]]
    assert len(active)*8==length
    shells = tree(rows,leaves,centers)
    selected = {}
    for s in shells:
        pattern = tuple(tuple(tuple(x<0 for x in e) for e in es) for es in s)
        selected.setdefault(pattern,s)
    for shell in selected.values():
        print('conditional',conditional(shell))
    module = pin()
    for base in leaves:
        rows.extend(tuple((base+abs(x)-1)*(1 if x>0 else -1) for x in e) for e in module)
    def report(u):
        return bytes(not any(u[abs(x)]==(x>0) for x in e) for e in rows)
    assert not any(report(X))
    print('formula',length,n,len(rows),sum(X))
    rng = Random(177)
    u = bytearray([0]+[rng.randrange(2) for _ in range(n)])
    d = bytearray([0]+[rng.randrange(2) for _ in range(n)])
    for a in active[:2]:
        u[a+1] = u[a]^d[a]^d[a+1]
        for pin_name in (middle[(a-1)//2][1]-255, middle[(a-1)//2][1]+255):
            u[pin_name] = d[pin_name]^1
    def views(u):
        for alpha,beta in product((0,1),repeat=2):
            w = bytearray(x^y for x,y in zip(u,d))
            for j,(_,name) in enumerate(middle):
                w[2*j+1] ^= alpha
                w[2*j+2] ^= alpha
                w[name] ^= beta
            yield report(w)
    def project(u):
        out = [0]*4
        for j,(i,b) in enumerate(slots):
            pair = u[2*j+1]^u[2*j+2]
            out[i] ^= pair
            out[0] ^= b*pair
        return out
    v = list(views(u))
    w = u.copy()
    for i in active[:2]:
        w[i] ^= 1
        w[i+1] ^= 1
    assert list(views(w))==v and project(u)==project(w)
    uniform = bytearray([0]+[rng.randrange(2) for _ in range(n)])
    for j,(k,_) in enumerate(middle):
        value = sum(r[k] for r in v)
        a = 2*j+1
        assert value<=1
        uniform[a+1] = uniform[a]^value^d[a]^d[a+1]
    assert project(uniform)==project(u)
    a,*p = project(u)
    target = (a + sum(b*x for b,x in zip(p,truth[1:])))%2
    assert all(sum(b*x for b,x in zip(test,X))%2==target for test in (u,w,uniform))
    print('matched flags',list(map(sum,v)),project(u),target)


if __name__=='__main__':
    check()
