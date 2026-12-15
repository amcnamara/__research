"""Two active sites in each endpoint component, with at most one deletion.

Bits are one-hot masks. An input literal (j,b) is false at b.
"""
from itertools import product
from collections import defaultdict
from dependent_parity_squares_around_one_clause import pair, raw


def square(c,d,l=0,r=0):
    """The first site of either pair has local low value zero."""
    return [(c,1,d,2*d,r),(2*c,1-l,d,2*d,r),
            (d,1,c,2*c,l),(2*d,1-r,c,2*c,l)]


def arm(c,d,e,t=0):
    y,a,z = d,2*d,4*d
    return ([(i,1,y,z,t) for i in (c,2*c)] +
            [(i,0,a,z,e^t) for i in (c,2*c)] +
            [(y,1,c,2*c,0),(a,1-e,c,2*c,0)])


def printed(n,contacts,B):
    H = [row for contact in contacts for law in contact for row in pair(*law)]
    F = [(s,v) for s,v in H if (s & ~v & ~B).bit_count() <= 1]
    assert len(H) == 2*len({s for s,_ in H})
    assert len(H)-len(F) == sum(len(t)==6 for t in contacts)
    return n,H,F,B


def encode(cnf,offset=2):
    """Two endpoint pairs per interaction. Only one passive site per path."""
    n,contacts,B,uses = offset,[],0,defaultdict(list)
    for clause in cnf:
        assert len(clause)==len({j for j,b in clause})==3
        P = [1 << (n+2*i) for i in range(4)]
        D = [1 << (n+8+3*i) for i in range(4)]
        B |= 2*sum(P+D[:3])+4*D[3]
        for i,(j,b) in enumerate(clause):
            uses[j].append(D[i])
            for p in P[i:i+2]:
                contacts.append(arm(p,D[i],1-b))
        contacts.extend([arm(P[0],D[3],0),arm(P[3],D[3],0,1)])
        n += 20
    for group in uses.values():
        if len(group)==1:
            continue
        if len(group)==2:
            group.append(1<<n)
            B |= 2 << n
            n += 2
        for i,d in enumerate(group):
            contacts.append(square(d,group[(i+1)%len(group)],0,1))
    return printed(n,contacts,B),uses


def phases(n,H,trace=None):
    """Two sites per component. Collect all forced local words before 2-SAT."""
    from implication_pair_selection import solve_binary
    S = raw.links(n,H)
    if S is None:
        return "OPEN",None
    blocks = raw.parts(S)
    if any(c.bit_count()!=2 for c in blocks):
        return "OPEN",None
    owner = {1<<j:k for k,c in enumerate(blocks,1) for j in raw.bits(c)}
    req = defaultdict(lambda:[0,0])
    for i,pairing in S.items():
        for a,arm in enumerate(pairing):
            for v in arm:
                m,b = v>>1,v&1
                src = owner[m&-m]
                if blocks[src-1]!=m or src==owner[i]:
                    return "OPEN",None
                scope,low = req[owner[i],src if b else -src]
                if scope&i:
                    return "OPEN",None
                req[owner[i],src if b else -src] = [scope|i,low|((1-a)*i)]
    impose = defaultdict(list)
    clauses = []
    for (k,x),(scope,v) in req.items():
        if scope!=blocks[k-1]:
            return "OPEN",None
        clauses.append((x,k if v.bit_count()%2 else -k))
        for y,w in impose[k]:
            if w!=v:
                clauses.append((x,y))
        impose[k].append((x,v))
    if trace is not None:
        trace.update(variables=len(blocks),direct=len(req),total=len(clauses))
    assignment = solve_binary(len(blocks),clauses)
    if assignment is None:
        return "NO",None
    out = 0
    for k,m in enumerate(blocks,1):
        demands = {v for x,v in impose[k] if (abs(x) in assignment)!=(x>0)}
        assert len(demands)<=1
        out |= next(iter(demands), (m&-m) if k in assignment else 0)
    assert all(out&m!=v for m,v in H)
    return "YES",out


def public(N,polys):
    for r in raw.presentations(raw.recover(N,polys)):
        verdict,w = phases(r.chart.n,raw.corner_list(r))
        if verdict=="NO":
            return verdict,None
        if verdict=="YES":
            out = r.lift(w)
            assert not raw.values(polys,raw.point(N,out))
            return verdict,out
    return "OPEN",None


def edge_cover(n,H):
    """Finite comparator. Use the two-site components as a variable cover."""
    S = raw.links(n,H)
    if S is None:
        return "OPEN",None,0
    covered = sum(c for c in raw.parts(S) if c.bit_count()==2)
    if any((m & ~covered).bit_count()==3 for m,a in H):
        return "OPEN",None,0
    from implication_pair_selection import solve_binary
    sites = [1<<k for k in raw.bits(covered)]
    for t,setting in enumerate(product((0,1),repeat=len(sites)),1):
        prefix = sum(j*b for j,b in zip(sites,setting))
        clauses = []
        for m,a in H:
            if (prefix^a) & m & covered:
                continue
            tail = [(j+1)*(-1 if a>>j&1 else 1) for j in raw.bits(m & ~covered)]
            if not tail:
                break
            clauses.append((tail[0],tail[-1]))
        else:
            answer = solve_binary(n,clauses)
            if answer is not None:
                w = prefix | (sum(1<<(j-1) for j in answer) & ~covered)
                assert all(w&m!=a for m,a in H)
                return "YES",w,t
    return "NO",None,t
