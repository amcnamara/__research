"""Check marked rank-one pencils and the three-pin path reconstruction."""
from collections import Counter, deque
from itertools import combinations
from random import Random


def dot(x,y):
    return (x&y).bit_count()%2


def rank(rows):
    pivots = {}
    for x in rows:
        while x:
            h=x.bit_length()
            if h not in pivots:
                pivots[h]=x
                break
            x ^= pivots[h]
    return len(pivots)


def poly_mod(a,b):
    while a and a.bit_length() >= b.bit_length():
        a ^= b << (a.bit_length()-b.bit_length())
    return a


def field(degree):
    modulus = next(f for f in range((1<<degree)+1,2<<degree,2)
                   if all(poly_mod(f,g) for k in range(1,degree//2+1)
                          for g in range((1<<k)+1,2<<k,2)))
    size = 1 << degree
    def mul(a,b):
        p = 0
        while b:
            if b&1:
                p ^= a
            a <<= 1
            b >>= 1
            if a & size:
                a ^= modulus
        return p
    return [[mul(a,b) for b in range(size)] for a in range(size)]


def gf_rank(matrix,mul):
    pivots = {}
    for vec in matrix:
        row = vec.copy()
        for j in range(len(row)):
            x = row[j]
            if not x:
                continue
            if j not in pivots:
                inv = mul[x].index(1)
                pivots[j] = [mul[inv][t] for t in row]
                break
            row = [a^mul[x][b] for a,b in zip(row,pivots[j])]
    return len(pivots)


def graph(n,mask):
    A=[0]*n
    for k,(i,j) in enumerate(combinations(range(n),2)):
        if mask>>k&1:
            A[i]|=1<<j
            A[j]|=1<<i
    return A


def even(A,x):
    return all(not(x>>i&1 and dot(r,x)) for i,r in enumerate(A))


def pencil_checks(rng):
    instances = principals = accepting = 0
    for r in (1,2,3):
        tab = field(1+r*(r+1)//2)
        for n in range(2,8):
            for _ in range(15):
                S=graph(n,rng.randrange(1<<(n*(n-1)//2)))
                for i in range(n):
                    S[i] |= rng.randrange(2)<<i
                qs = [rng.randrange(1<<n) for j in range(r)]
                p = rng.randrange(1<<n)
                C = [[w>>j&1 for j in range(n)] for w in S]
                amp = 1
                for q in qs:
                    amp = tab[amp][2]
                    for i in range(n):
                        for j in range(n):
                            if q>>i & q>>j & 1:
                                C[i][j] ^= amp
                found = False
                ground = any(even(S,x) and dot(p,x) and all(not dot(q,x) for q in qs)
                             for x in range(1 << n))
                for mask in range(1<<n):
                    I=[i for i in range(n) if mask>>i&1]
                    R=[[C[i][j] for j in I] for i in I]
                    rr=gf_rank(R,tab)
                    assert rr == rank([S[i]&mask for i in I]+[q&mask for q in qs])
                    if rr < len(I):
                        D=[[C[i][j]^(p>>i & p>>j & 1) for j in I] for i in I]
                        if gf_rank(D,tab)==len(I):
                            found=True
                    principals += 1
                assert found == ground
                accepting += found
                instances += 1
    return instances,principals,accepting


def path(A,s,t,allowed,blocked_edge):
    if not ((allowed>>s&1) and (allowed>>t&1)):
        return 0,0
    seen = {s:1<<s}
    stack = deque([s])
    while stack:
        i = stack.popleft()
        neighbors = A[i]&allowed
        if i==blocked_edge[0]:
            neighbors &= ~(1<<blocked_edge[1])
        if i==blocked_edge[1]:
            neighbors &= ~(1<<blocked_edge[0])
        for j in range(len(A)):
            if neighbors>>j&1 and j not in seen:
                seen[j]=seen[i]|1<<j
                stack.append(j)
    return seen.get(t,0),sum(1<<i for i in seen)


def pin_solver(A,T):
    pins=sum(1<<i for i in T)
    odd=[i for i in T if dot(A[i],pins)]
    if not odd:
        return pins,'direct'
    x,y=odd
    z=next(i for i in T if i not in odd)
    xy=(x,y)
    allowed=(1<<len(A))-1
    allowed &= ~(1<<z | (A[z]&~pins))
    direct,Cx=path(A,x,y,allowed,xy)
    if direct:
        return direct|pins,'path'
    _,Cy=path(A,y,y,allowed,xy)
    for a in range(len(A)):
        if not (A[z]&~pins)>>a&1:
            continue
        for b in range(len(A)):
            if b==a or not (A[z]&~pins&~A[a])>>b&1:
                continue
            left,_=path(A,x,a,(Cx|1<<a)&~A[b],xy)
            right,_=path(A,y,b,(Cy|1<<b)&~A[a],xy)
            if left and right:
                return left|right|pins, 'petals' if A[x]>>z&1 else 'cycle'
    return 0,'reject'


def pin_checks(rng):
    outcomes=Counter()
    high_terminal=0
    for n in range(3,9):
        population=range(1<<(n*(n-1)//2)) if n<=5 else [
            rng.randrange(1<<(n*(n-1)//2)) for _ in range(190)]
        for m in population:
            A=graph(n,m)
            legal=[x for x in range(1<<n) if even(A,x)]
            high={i for i,r in enumerate(A) if r.bit_count()>3}
            for T in combinations(range(n),3):
                if not high<=set(T):
                    continue
                pin=sum(1<<i for i in T)
                ground=any((x&pin)==pin for x in legal)
                sol,status=pin_solver(A,T)
                assert bool(sol)==ground and (not sol or (sol&pin)==pin and even(A,sol))
                high_terminal += bool(high)
                outcomes[status]+=1
    return dict(sorted(outcomes.items())),high_terminal


def blocks(A):
    order = [-1]*len(A)
    low = [-1]*len(A)
    edges = []
    result = []
    tick = 0
    def visit(v,parent):
        nonlocal tick
        order[v] = low[v] = tick
        tick += 1
        for w in range(len(A)):
            if not A[v]>>w&1:
                continue
            if order[w]==-1:
                edges.append((v,w))
                visit(w,v)
                low[v] = min(low[v],low[w])
                if low[w] >= order[v]:
                    members = set()
                    while edges:
                        e = edges.pop()
                        members.update(e)
                        if e==(v,w):
                            break
                    result.append(members)
            elif w!=parent and order[w]<order[v]:
                edges.append((v,w))
                low[v] = min(low[v],order[w])
    for v in range(len(A)):
        if order[v]==-1:
            visit(v,-1)
    return result


def block_oracle(A,T):
    n = len(A)
    B = blocks(A)
    tree = [set() for _ in range(n+len(B))]
    for j,V in enumerate(B):
        for v in V:
            tree[v].add(n+j)
            tree[n+j].add(v)
    pending = [i for i,r in enumerate(tree) if len(r)<=1 and i not in T]
    for i in pending:
        if not tree[i]:
            continue
        v = tree[i].pop()
        tree[v].remove(i)
        if len(tree[v])<=1 and v not in T:
            pending.append(v)
    tables = []
    difficult = 0
    for j,V in enumerate(B):
        ports = tree[n+j]
        assert len(ports)<=3
        if not ports:
            continue
        allowed = sum(1<<i for i in V)
        interface = sum(1<<i for i in ports)
        outcomes = set()
        sub = interface
        while True:
            active = allowed&~(interface^sub)
            pins = [i for i in ports if sub>>i&1]
            if len(pins)<2:
                ok=True
            elif len(pins)==2:
                a,b=pins
                ok=not A[a]>>b&1 or path(A,a,b,active,(a,b))[0]
            else:
                difficult+=1
                # Literal enumeration stands in for the one allowed three-pin call.
                ok=any(not x&~active and x&sub==sub and even(A,x) for x in range(1<<n))
            if ok:
                outcomes.add(sub)
            if not sub:
                break
            sub=(sub-1)&interface
        tables.append((interface,outcomes))
    assert difficult<=1
    required=sum(1<<i for i in T)
    # The small instance verifier enumerates consistent shared bits instead of tree DP.
    possible=any(x&required==required and all(x&m in tab for m,tab in tables)
                 for x in range(1<<n))
    return possible,difficult


def block_checks(rng):
    cases = triple = 0
    for n in range(4,10):
        for _ in range(45):
            A=graph(n,rng.randrange(1<<(n*(n-1)//2)))
            legal=[x for x in range(1<<n) if even(A,x)]
            for T in rng.sample(list(combinations(range(n),3)),4):
                wanted=sum(1<<i for i in T)
                ok,d=block_oracle(A,T)
                assert ok==any(x&wanted==wanted for x in legal)
                cases+=1
                triple+=d
    return cases,triple


def two_ports(rng):
    cases=0
    for n in range(2,8):
        ports=3
        for _ in range(60):
            A=graph(n,rng.randrange(1<<(n*(n-1)//2)))
            A[0]&=~2
            A[1]&=~1
            connected=bool(path(A,0,1,(1<<n)-1,(0,1))[0])
            for p in range(4):
                terms=set()
                for s in range(1<<n):
                    if s&ports!=p:
                        continue
                    if all(not(s>>i&1 and dot(s,r)) for i,r in enumerate(A) if i>=2):
                        terms.add(sum((dot(r,s) if p>>i&1 else 0)<<i
                                      for i,r in enumerate(A[:2])))
                assert terms==({0,3} if p==3 and connected else {0})
                cases+=1
    return cases


if __name__=='__main__':
    rng=Random(617)
    print('instances, principal radicals, accepting pencils',pencil_checks(rng))
    print('pin cases and instances having high-degree terminals',pin_checks(rng))
    print('block trees, trees with a possible three-pin block, two-port states',block_checks(rng),two_ports(rng))
