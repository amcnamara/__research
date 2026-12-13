from itertools import product
from collections import Counter
from fractions import Fraction
from random import Random

import networkx as nx

from permuted_singletons_on_cycles_of_paired_prism_contacts import CycleContacts
from pricing_open_implication_paths_at_a_numbered_prism_marker import PathSampler, members


def fixture(t,copies=1,*,graph=None,reverse=True,seed=467):
    """Two open paths per module, one shared orbit. Optional attached unit graph."""
    sigma = []
    route = []
    anchor = []
    legs = []
    def crossing(left,right):
        n = len(sigma)
        sigma.extend((n,None,None))
        left.append(n+1)
        right.append(n+2)
    for cell in range(copies):
        start = len(sigma)
        sigma.extend((start+4,None,start+3,start+1,None,start))
        a,b = [],[]
        for i in range(t):
            crossing(a,b)
        crossing(a,anchor)
        crossing(b,anchor)
        if reverse:
            b.reverse()
        else:
            Random(seed+cell).shuffle(b)
        legs.extend(((a,start+1,start+5),(b,start+4,start+2)))
    if graph is not None:
        if set(graph)!=set(range(len(graph))) or not nx.is_connected(graph):
            raise ValueError("need consecutive labels on a connected graph")
        rows = [anchor]+[[] for _ in range(1,len(graph))]
        for i,j in graph.edges():
            crossing(rows[i],rows[j])
        route.extend(rows[1:])
    def opposite(i):
        return 3*(i//3)+3-i%3
    for row,i,j in legs:
        for x,y in zip([i]+row,row):
            sigma[x] = opposite(y)
        sigma[row[-1]] = j
    for row in route+[anchor]:
        for x,y in zip(row,row[1:]+row[:1]):
            sigma[x] = opposite(y)
    h = CycleContacts.triangle_system(sigma)
    return h,legs,anchor

def tap(h,legs,slot=-2,inverted=False):
    return 9*(h.n+legs[0][0][slot])+(0 if inverted else 2)

def direct(h):
    # Only one active or none per triangle. Test the actual destination coverage.
    for row in product(range(-1,3),repeat=h.n//3):
        x = frozenset(3*i+j for i,j in enumerate(row) if j>=0)
        if all(row[h.sigma[i]//3] not in (-1,h.sigma[i]%3) for i in x):
            yield x


def length_test():
    for t in range(1,7):
        n = t+1
        h,legs,anchor = fixture(t)
        truth = Counter()
        for chosen in direct(h):
            lengths = []
            for row,_,_ in legs:
                w = [int(j in chosen) for j in row]
                assert sorted(w)==w
                lengths.append(sum(w))
            assert len({i in chosen for i in anchor})==1
            flags = tuple(next((j for j in range(3) if 3*i+j in chosen),-1)
                          for i in range(2))
            truth[flags+tuple(lengths)+(int(anchor[0] in chosen),)]+=1
        for k in range(1,n+1):
            from pricing_open_implication_paths_at_a_numbered_prism_marker import boxes
            mass,goal = [0,0],[0,0]
            for i,j in product(range(-1,3),repeat=2):
                lx,ly = n*(i==1),n*(j==1)
                ux,uy = n*(j in (0,1)),n*(i in (0,1))
                for bit in (0,1):
                    lo,hi = max(lx,k if bit else 0),min(ux,n if bit else k-1)
                    for x,y in product(range(lo,hi+1),range(ly,uy+1)):
                        for u,v in product(range(lo,x+1),range(ly,y+1)):
                            for c in (0,1):
                                assert truth[i,j,u,v,c]>=truth[i,j,x,y,c]
                        goal[bit]+=sum(truth[i,j,x,y,c] for c in (0,1))
                    for (u,r),(v,s) in product(boxes(lo,hi,1),boxes(ly,uy,1)):
                        mass[bit]+=(r-u+1)*(s-v+1)*sum(truth[i,j,u,v,c] for c in (0,1))
            assert sum(goal)==sum(truth.values())
            assert all(z<=p<=4*z for z,p in zip(goal,mass))
            if k==2:
                print("direct threshold",n,goal,mass)
            if (n,k)==(5,2):
                assert goal==[21,10] and mass==[22,13]


def audit_table(sampler):
    """Enumerate every charged pair and count every accepted label list."""
    actual = Counter()
    for row in sampler.both.rows:
        offered = 0
        for cell in product(*(range(i,j+1) for i,j in row.ranges)):
            free = row.free
            while True:
                if not any(sampler.adj[j]&free for j in members(free)):
                    offered+=1
                    labels = sampler.lift_if_legal(row,cell,free|row.required)
                    if labels is not None:
                        actual[labels]+=1
                if not free:
                    break
                free = (free-1)&row.free
        assert offered==row.mass
    assert all(v==1 for v in actual.values())
    return set(actual)


def exact(h,marks,scale):
    legal = {tuple(sorted(h.selection(x))) for x in direct(h)}
    for m in marks:
        s = PathSampler(h.triples,m,epsilon=None,scale=scale)
        assert audit_table(s)==legal
        for b,z in enumerate(s.sectors):
            count = sum(((m in p)==b) for p in legal)
            assert count<=z.mass<=count*Fraction(scale+1,scale)**s.dimension
            if count:
                assert s.draw(Random(9008),bit=b) in legal
            else:
                assert not z.rows


def small():
    for t in (1,4):
        h,legs,anchor = fixture(t)
        exact(h,range(len(h.triples)),1)
        exact(h,range(0,len(h.triples),9),3)
        sampler = PathSampler(h.triples,tap(h,legs),epsilon=None)
        print("all marks",t,len(h.triples),[int(z.mass) for z in sampler.sectors])
        if t==4:
            assert [z.mass for z in sampler.sectors]==[22,13]
    # Uniform random permutations conditioned on the stated simple triangle promise.
    rng = Random(7100)
    cases = Counter()
    for n in (2,3,4,5):
        seen = set()
        while len(seen)<(6 if n==2 else 14):
            perm = list(range(3*n))
            rng.shuffle(perm)
            if tuple(perm) in seen or any(i!=j and i//3==j//3 for i,j in enumerate(perm)):
                continue
            if any(sum(perm[j]==j for j in range(i,i+3))>1 for i in range(0,len(perm),3)):
                continue
            try:
                h = CycleContacts.triangle_system(perm)
            except AssertionError:
                continue
            seen.add(tuple(perm))
            k = rng.randrange(len(h.triples))
            exact(h,[k,(k+1)%len(h.triples)],1)
            s = PathSampler(h.triples,k,epsilon=None)
            cases[len(s.breaks),s.dimension] += 1
    print("general small samples",cases)


def independent(t,copies,blocked,inv=False,reverse=True):
    # Count from the order in which the actual paths meet each crossing.
    n = t+1
    if blocked:
        # x must be zero. y ends before the contact with the occupied orbit.
        j = 0
        if not reverse:
            assert copies==1
            _,legs,orbit = fixture(t,reverse=False)
            j = legs[1][0].index(orbit[1]-1)
        return n-j+2,0
    if reverse:
        all_off = 2*n+4
        selected = n*(n-1)//2
        if inv:
            all_off -= n+1
            selected += n+1
        return all_off,selected
    h,legs,_ = fixture(t,reverse=False)
    first,second = [row for row,_,_ in legs]
    pos = {v:i for i,v in enumerate(second)}
    limit = n+1
    sizes = [limit]
    for v in reversed(first):
        mate = 3*(v//3)+3-v%3
        if mate in pos:
            limit = min(limit,n-pos[mate])
        sizes.append(limit)
    k = 1 if inv else 2
    return 2+sum(sizes[:k]),sum(sizes[k:])


def power(t,copies,inv=False,reverse=True):
    a,b = independent(t,copies,False,inv,reverse)
    u,v = independent(t,copies,True,inv,reverse)
    return a*(a+b)**(copies-1)+u**copies,b*(a+b)**(copies-1)


def growing():
    from check_all_three_addresses_on_the_fixed_pair_prism_guard import solve
    rng = Random(299)
    for t,copies,reverse in ((4,4,True),(32,3,True),(128,2,True),(128,1,False)):
        h,legs,anchor = fixture(t,copies,reverse=reverse)
        assert nx.is_connected(h.net.graph())
        for inv in (False,True):
            m = tap(h,legs,inverted=inv)
            target = power(t,copies,inv,reverse)
            if inv:
                target = target[::-1]
            s = PathSampler(h.triples,m,epsilon=None)
            assert s.dimension==2*copies and len(s.orbits)==1
            costs = tuple(int(r.mass) for r in s.sectors)
            assert all(y<=x<=(1<<s.dimension)*y for x,y in zip(costs,target))
            print("connected",t,copies,reverse,inv,"true",target,"charged",costs,
                  "unpruned, boxes, retained",s.stats["tuples"],s.stats["inspected"],
                  s.stats["positive"],flush=True)
            for b in (0,1):
                s.draw(rng,bit=b)
            if inv:
                continue
            if reverse:
                assert solve(h.triples,m,368)[0]==target
            else:
                try:
                    solve(h.triples,m,368)
                except ValueError as exc:
                    assert exc.args[0][0]=="candidate product cap"
                    print("earlier join",exc)
                else:
                    raise AssertionError("expected the old product cap")
                fine = PathSampler(h.triples,m,scale=s.dimension,epsilon=None)
                assert all(z.mass<3*x for z,x in zip(fine.sectors,target))


if __name__=="__main__":
    length_test()
    small()
    growing()
