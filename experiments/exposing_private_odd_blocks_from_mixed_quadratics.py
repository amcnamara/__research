"""Detect and lift odd six-coordinate blocks from public quadratic rows.

No local chart, partition, old point, coupling or output basis is an input.
The old quadratic_triple_planes pivot is called only after acquiring the
actual three-dimensional output spaces and the outgoing linear maps.
"""
from itertools import combinations
from random import Random

from repairing_private_pairs_on_a_common_quadratic_space import (
    acquire, add, adjoints, affine, apply, basis, blocks, complement,
    encode, kernel, local_row, mixed, polars, reduce_pairs, solver,
    transpose, units, values)
from quadratic_triple_planes import EDGES, Site, linear_values, try_coupled


def polar_image(n,P,U):
    return basis(v for x in U for v in transpose(n,[apply(M,x) for M in P]))


def sections(n,P,log):
    N = kernel(n,(v for M in P for v in M))
    if N:
        return
    for X in blocks(n,adjoints(n,P),log):
        U = basis(transpose(n,X))
        if len(U)!=6:
            continue
        B = polar_image(n,P,U)
        if len(B)==3:
            yield U,B


def grouped(n,F,log):
    """Check simultaneous exposure. No promise on a declined trial."""
    P = list(polars(n,F))
    pairs = list(sections(n,P,log))
    if not pairs:
        return
    U,B = map(list,zip(*pairs))
    D = sum(U,[])
    H = sum(B,[])
    positions,relations = solver(H)
    if relations or len(basis(D))!=len(D):
        return
    if any((apply(M,x)&y).bit_count()%2
           for A,C in combinations(U,2) for x in A for y in C for M in P):
        return
    jumps = []
    for A in U:
        cols = [positions(values(F,u)^values(F,0)) for u in A]
        if None in cols:
            return
        jumps.append(cols)
    for i,A in enumerate(U):
        # Summing the product of the three local zero indicators picks
        # the coefficient of the highest-degree monomial in these six bits.
        if not sum(at(positions(values(F,apply(A,y))^values(F,0)),i)==0
                   for y in range(64))%2:
            return
    return U,H,jumps,positions


def at(x,i):
    return (x>>(3*i))&7


def couplings(sites,links):
    """M[i][j] is the map from centered output j to the moment at i."""
    M = []
    for s,row in zip(sites,links):
        linear = linear_values(s.moment)
        M.append([[apply(linear,t) for t in col] for col in row])
    return M


def plane_flags(M):
    """All maps have three columns. Try at most two roots per component."""
    k = len(M)
    # Nodes 2i and 2i+1 carry the second direction and plane normal.
    edges = [[] for _ in range(2*k)]
    for i,row in enumerate(M):
        for j,A in enumerate(row):
            if not any(A):
                continue
            if len(basis(A))!=3:
                return
            for u,v,B in [(2*j,2*i+1,A),(2*i,2*j+1,transpose(3,A))]:
                inverse,_ = solver(B)
                edges[u].append((v,B))
                edges[v].append((u,[inverse(a) for a in units(3)]))

    def extend(data,u,a):
        data[u] = a
        todo = [u]
        for p in todo:
            for v,B in edges[p]:
                b = apply(B,data[p])
                if v in data and data[v]!=b:
                    return False
                if v not in data:
                    data[v] = b
                    todo.append(v)
        return True

    def search(u):
        for a in range(1,8):
            left = {}
            if not extend(left,u,a):
                continue
            for b in range(1,8):
                data = left.copy()
                if u+1 not in data and not extend(data,u+1,b):
                    continue
                if all(not (data[j]&data[j^1]).bit_count()%2 for j in data):
                    return data

    result = {}
    for i in range(k):
        if 2*i not in result:
            data = search(2*i)
            if not data:
                return
            result.update(data)
    return [(result[2*i],result[2*i+1]) for i in range(k)]


def full_ports(sites,links,bias):
    """Reduce a coupled three-bit relation even at full variation rank."""
    flags = plane_flags(couplings(sites,links))
    if not flags:
        return
    k = len(flags)
    planes = [[next(x for x in range(1,8) if x!=r and not (x&v).bit_count()%2),r]
              for r,v in flags]
    for s in sites:
        assert all(s.mu[d][w]==(int(not w)^1^s.mu[d][0]^
                                 ((w&s.moment[d]).bit_count()%2))
                   for d in range(8) for w in range(8))

    def residual(a,b):
        w = [apply(T,((a>>j)&1)|(((b>>j)&1)<<1)) for j,T in enumerate(planes)]
        targets = bias.copy()
        for i,row in enumerate(links):
            for j,col in enumerate(row):
                targets[i] ^= apply(col,w[j]^sites[j].h)
        val = sum((1^s.mu[t][z])<<i for i,(s,t,z) in enumerate(zip(sites,targets,w)))
        return val,targets,w

    zero = residual(0,0)[0]
    cols = [residual(0,t)[0]^zero for t in units(k)]
    a = 0
    for i,t in enumerate(units(k)):
        if len(basis(c&((2*t)-1) for c in cols[:i+1]))==i:
            cols[i] ^= t
            a |= t
    inverse,null = solver(cols)
    assert not null
    b = inverse(residual(a,0)[0])
    check,targets,w = residual(a,b)
    assert not check
    return [s.options[d][z][0] for s,d,z in zip(sites,targets,w)]


def solve(n,F):
    F = tuple(map(frozenset,F))
    if n<0 or any(x<0 or x.bit_length()>n or x.bit_count()>2 for f in F for x in f):
        raise ValueError("Boolean quadratics expected")
    log = {}
    view = grouped(n,F,log)
    if not view:
        return "outside",None,log
    U,H,jumps,position = view
    C = complement(n,sum(U,[]))
    G = [local_row(add(F,h),0,C) for h in kernel(len(F),H)]
    if len(G)<=1:
        # Price the last original equation before saturating. A single
        # rank-four quadric can produce five low rows.
        from choosing_an_affine_retraction_of_mixed_public_equations import terminal
        c = terminal(len(C),G)
        status = "verified" if c is not None else "empty"
        trace = [("original",len(G))]
    else:
        status,c,trace = affine(len(C),G)
    log["core"] = len(C),len(G),trace
    if status!="verified":
        return status,None,log
    x = apply(C,c)
    bias = position(values(F,x))
    sizes = log["sizes"] = []
    sites = []
    links = [[] for _ in U]
    for i,A in enumerate(U):
        # Find the linear map leaving this block in all other outputs.
        off = [(z ^ (at(z,i)<<(3*i))) for z in jumps[i]]
        out = basis(transpose(len(H),off))
        if len(out)>3:
            return "outside",None,log
        ports = out + complement(6,out)[:max(0,2-len(out))]
        section = solver(transpose(6,ports))[0]
        for j,row in enumerate(links):
            row.append([at(apply(off,section(t)),j) for t in units(len(ports))])
        local = [at(position(values(F,x^apply(A,v))^values(F,x)),i)
                 for v in range(64)]
        site = Site(ports,[0]*6,table=local)
        rank = len(basis(linear_values(site.moment)))
        sizes.append((len(out),rank))
        sites.append(site)
    target = [at(bias,i) for i in range(len(U))]
    if all(r<=2 for _,r in sizes):
        sol = try_coupled(sites,links,target,Random(1))
    elif all(k==3 for k,_ in sizes):
        sol = full_ports(sites,links,target)
        if sol is None:
            return "outside",None,log
    else:
        return "outside",None,log
    for block,z in zip(U,sol):
        x ^= apply(block,z)
    if values(F,x):
        raise ArithmeticError("failed lift")
    return "verified",x,log


def read(rows):
    rows = tuple(map(tuple,rows))
    if any(len(c)!=3 or 0 in c or len(set(map(abs,c)))!=3 for c in rows):
        return "outside",None,{}
    data = acquire(rows)
    if data is None:
        return "outside",None,{}
    n,F,expand,_,_ = data
    status,x,log = solve(n,F)
    if status!="verified":
        return status,None,log
    word = expand(x)
    if set(word)!={abs(i) for row in rows for i in row} or not all(
            any(word[abs(i)]==int(i>0) for i in row) for row in rows):
        return "outside",None,log
    log["primary"] = x
    return status,word,log


def source(k,ports=(),bad=None):
    rows = [{0,3,12}]
    if bad is not None:
        rows += [{1} if bad else {0,1},{4}]
    for j in range(k):
        for edges,tail in zip(EDGES,[{5,10,12},{9},{0,6,8}]):
            rows.append({((1<<a)|(1<<b))<<(4+6*j) for a,b in edges}^tail)
    for i in range(k):
        for j in range(k):
            if i!=j:
                for t,form in enumerate(ports):
                    for d in units(6):
                        if form&d:
                            rows[len(rows)-3*k+3*i+t] ^= {d<<(4+6*j)}
    return rows

def full(k,unequal=False,bad=None,grid=0):
    """Full second-moment maps at every nontrivial interface."""
    ports = next(q for q in combinations(units(6),3)
                 if len(basis(linear_values(Site(q,[0]*6).moment)))==3)
    inverse,_ = solver(linear_values(Site(ports,[0]*6).moment))
    rows = source(k,(),bad)
    start = len(rows)-3*k
    # In the grid family all old tails vanish at (1,1,0,0).
    if grid:
        for i in range(k):
            rows[start+3*i+2] ^= {0}
    rng = Random(26)
    for i in range(k):
        for j in range(k):
            if i==j:
                continue
            M = units(3)
            if grid:
                assert grid*grid==k
                a,b = divmod(i,grid)
                x,y = divmod(j,grid)
                adjacent = int(abs(a-x)+abs(b-y)==1)
                M = [1,4,2^adjacent]
            if unequal:
                while True:
                    M = rng.sample(range(1,8),3)
                    if len(basis(M))==3:
                        break
            for p,m in zip(ports,M):
                for t in units(3):
                    if t&inverse(m):
                        rows[start+3*i+t.bit_length()-1] ^= {p<<(4+6*j)}
    return rows

def primary():
    from linear_couplings_of_hidden_quadratic_sat_factors import Couplings
    from quadratic_triple_planes import QUADRATIC, projection
    # Directly count the five independent local choices on the grid control.
    choices = [y for y,z in enumerate(QUADRATIC)
               if not z and not projection((1,8,32),y)]
    assert len(choices)==5
    for k in (1,2,3,4,9):
        grid = {4:2,9:3}.get(k,0)
        n = 4+6*k
        raw = full(k,grid=grid)
        if grid:
            for y in choices:
                assert not values(raw,3|sum(y<<(4+6*j) for j in range(k)))
        F = mixed(n,raw,37)
        status,x,log = solve(n,F)
        assert status=="verified" and not values(F,x)
        if k>=2:
            assert log["sizes"]==[(3,3)]*k
        if k<=3:
            assert not reduce_pairs(n,F)[3]["labels"]
            assert affine(n,F)[0]=="outside"
            ranks = Couplings(n,len(F),lambda z: values(F,z)).ranks
            assert ranks==(len(F),)
        if k in (2,3,4):
            trial = solve(n,mixed(n,full(k,True),37))
            assert trial[0]=="outside" and trial[2]["sizes"]==[(3,3)]*k
        print("core, sites, variables, grid, word",log["core"],k,n,grid,x,flush=True)


def signed(k,sign,bad=None,*,two=False,grid=0):
    n = 4+6*k
    raw = source(k,(1,2),bad) if two else full(k,bad=bad,grid=grid)
    F = mixed(n,raw,37)
    rows,_ = encode(n,F,sign,37,preserve=bad is None)
    status,word,log = read(rows)
    assert status==("empty" if bad else "verified")
    print("signed",k,sign,bad,two,grid,len(rows),status,log.get("primary"),flush=True)
    return rows,word


def transport():
    """Independently solve all binary line-plane choices on two sites."""
    from itertools import product
    options = [(r,v) for r in range(1,8) for v in range(1,8)
               if not (r&v).bit_count()%2]
    maps = [list(M) for M in product(range(1,8),repeat=3) if len(basis(M))==3]
    assert len(maps)==168
    def ok(M,left,right):
        r,v = left
        s,w = right
        return apply(M,s)==v and apply(transpose(3,M),r)==w
    rng = Random(18)
    good = 0
    for A in maps:
        B = rng.choice(maps)
        flags = plane_flags([[[0]*3,A],[B,[0]*3]])
        hits = [(a,b) for a,b in product(options,repeat=2) if ok(A,a,b) and ok(B,b,a)]
        assert (tuple(flags) in hits if flags else not hits)
        good += bool(hits)
    print("two-way maps, propagation successes",len(maps),good,flush=True)


if __name__=="__main__":
    from obtaining_public_pins_for_linked_six_bit_quadrics import original
    from reading_switch_witnesses_at_the_actual_public_address_rows import packet
    transport()
    primary()
    tiny = packet()
    for sign in (0,1):
        signed(1,sign)
        signed(2,sign,two=True)
        rows,word = signed(2,sign)
        original(rows,word,sign,tiny)
        for bad in (False,True):
            signed(2,sign,bad,two=True)
        signed(3,sign)
        rows,word = signed(4,sign,grid=2)
        original(rows,word,sign)
