"""Recover coupled row signs on the torus. The verifier retains the old edge names."""
from collections import Counter,defaultdict
from itertools import product

import networkx as nx

from check_two_selector_boundaries_in_a_prism_guard import scramble
from a_common_horn_orientation_on_many_prism_selectors import HornJoins
from intersecting_signed_attachments_on_the_same_three_guard_selectors import (
    Joint,First,solve_gf2)
from signed_gate_recovery_for_qhorn_prism_markers import SignedGuard
from reading_the_guarded_split_twice_at_the_numbered_prism_marker import Delay
from tripartite_prism_groups_on_a_cubic_torus import affine,torus,forward,one


def force_rows(guard,pending):
    # Incident-row worklist as in check_numbered_branch_taps_on_the_switched_prism.
    # Start before any propagation, including the repeated entries of the zero rail.
    at = defaultdict(list)
    for row in guard.rows:
        for x in set(row):
            at[x].append(row)
            if row.count(x)>1:
                pending.append((x,0))
    fixed = {}
    while pending:
        x,b = pending.pop()
        if x in fixed:
            assert fixed[x]==b
            continue
        fixed[x] = b
        for row in at[x]:
            rem = 1-sum(fixed.get(y,0) for y in row)
            free = [y for y in row if y not in fixed]
            assert 0<=rem<=len(free)
            if rem==0 or len(free)==1:
                pending.extend((y,rem) for y in free)
    return fixed


def residual(guard):
    fixed = force_rows(guard,[(guard.mark,1^guard.inverted)])
    live = set()
    for row in guard.rows:
        rem = 1-sum(fixed.get(x,0) for x in row)
        free = tuple(sorted(x for x in row if x not in fixed))
        if free:
            assert len(free)==len(set(free))>=2 and rem==1
            live.add(free)
        else:
            assert rem==0
    return fixed,tuple(sorted(live))


def old_price(rec,guard,cells):
    exposed = residual(guard)
    old = Delay(guard.names,exposed,len(rec.triples))
    # A disjoint subfamily in the actual surviving ternaries charges even an
    # optimal static exposure set. Check the original greedy charge as well.
    used = set()
    exposed_names = set(old.branch)
    for row in old.rows:
        if len(row)!=3:
            continue
        assert not exposed_names.isdisjoint(row)
        if used.isdisjoint(row):
            used.update(row)
    pack = len(used)//3
    cap = len(rec.triples).bit_length()
    assert len(old.branch)>=pack>=3*cells>cap
    print("disjoint live triples, old pins, cap",pack,len(old.branch),cap,flush=True)


def close_rows(rec,guard,w):
    pending = list(zip(guard.primary,w,strict=True)) if w is not None else []
    pending.append((guard.mark,guard.inverted^int(w is not None)))
    fixed = force_rows(guard,pending)
    assert fixed.keys()==guard.names
    assert all(sum(fixed[x] for x in row)==1 for row in guard.rows)
    true = {x for x,b in fixed.items() if b}
    if w is None:
        assert true==guard.default
    chosen = guard.lift(true)
    assert ((rec.marker in chosen)^rec.inverted)==(w is not None)
    assert 3*len(chosen)==len(rec.triples)
    assert all(len({rec.triples[i][k] for i in chosen})==len(chosen) for k in range(3))
    return true


def compare():
    n,f = one()
    for inv in (False,True):
        rec = forward(n,f,inv)
        g = SignedGuard(rec,allow_rail_first=True)
        fixed,left = g.propagate(0)
        assert residual(g)==g.propagate(1)
        assert not left and fixed.keys()==g.names
        assert close_rows(rec,g,None)=={x for x,b in fixed.items() if b}
        word = Joint(g.clauses).ordered({})
        w = tuple(word[i] for i in range(1,n+1))
        assert close_rows(rec,g,w)==g.complete(w)
    print("full-scan and incident-row closures agree on both rails",flush=True)


def graph(n,eqs):
    endpoints = {i:[] for i in range(1,n+1)}
    for i,(tri,rhs) in enumerate(eqs):
        assert len(tri)==len(set(tri))==3
        for e in tri:
            endpoints[e].append(i)
    g = nx.Graph()
    for e,ends in endpoints.items():
        assert len(ends)==2
        g.add_edge(*ends,slot=e)
    assert len(g.edges)==n and set(dict(g.degree).values())=={3}
    assert nx.is_connected(g)
    for v in g:
        assert nx.is_connected(nx.subgraph_view(g,filter_node=lambda x:x!=v))
    return g


def charge(n,eqs,g):
    # Compute all solutions by choosing the complementary chords of a tree.
    # When the sum of the incident RHS values is odd, the last vertex fails.
    tree = nx.bfs_tree(g,0)
    order = list(nx.topological_sort(tree))[::-1]
    incoming = {j:g[i][j]["slot"] for i,j in tree.edges()}
    chords = sorted(set(range(1,n+1))-set(incoming.values()))
    total = count = 0
    histogram = Counter()
    for free in product((0,1),repeat=len(chords)):
        word = dict(zip(chords,free,strict=True))
        for i in order:
            edge,rhs = eqs[i]
            if i:
                x = incoming[i]
                word[x] = (rhs+sum(word[z] for z in edge if z!=x))%2
            elif sum(word[z] for z in edge)%2!=rhs:
                break
        else:
            assert all(sum(word[z] for z in e)%2==v for e,v in eqs)
            zeros = n-sum(word.values())
            # In the all-odd case, each nonconstant vertex sees two zero edges.
            assert sum(any(not word[x] for x in e) for e,v in eqs)==zeros
            histogram[zeros] += 1
            total += (11**3*42)**len(eqs)*11**zeros*42**(len(eqs)-zeros)
            count += 1
    return len(chords),count,total,dict(sorted(histogram.items()))


def test(side,bad,*,received):
    n,eqs = torus(side,bad)
    g = graph(n,eqs)
    if side==3:
        dim,count,expected,hist = charge(n,eqs,g)
        print("bad, chords, count, marked weight, zeros",bad,dim,count,expected,hist,flush=True)
        assert dim==side**2+1 and count==(0 if bad else 1<<dim)
    N,rows = affine(n,eqs)
    assert len(set(frozenset(map(abs,c)) for c in rows))==len(rows)
    signed,labels = scramble(N,rows)
    if received:
        rec = forward(N,signed,bad)
        guard = SignedGuard(rec,allow_rail_first=True)
        print("received, signed rows",len(rec.triples),len(guard.clauses),flush=True)
        close_rows(rec,guard,None)
        old_price(rec,guard,5*len(eqs))
        clauses = guard.clauses
        assert guard.n==N
    else:
        clauses = signed
    # Compare the three local rules. The smaller numbered checks run the full stack.
    for reader,failure in ((HornJoins,"no certified common Horn"),
                           (First,"no certified selector-first")):
        try:
            reader(clauses)
        except ValueError as exc:
            assert failure in str(exc)
        else:
            raise AssertionError("older local rule handled the torus")
    joint = Joint(clauses)
    out = joint.ordered({})
    witness = tuple(out[x] for x in range(1,N+1)) if out else None
    if received and witness:
        close_rows(rec,guard,witness)
    assert len(joint.fixed)==4
    assert len(joint.blocks)==5*len(eqs)
    assert len(joint.groups)==len(eqs) and all(len(t)==4 for t in joint.groups.values())
    assert len(joint.rows)==4+len(eqs)
    assert (solve_gf2(joint.rows) is None)==bad
    assert bool(witness)!=bad
    # Inspect learned equations only now, in the held-out generating frame.
    wanted = {(sum(1<<(abs(labels[x])-1) for x in tri),
               (rhs+sum(labels[x]<0 for x in tri))%2) for tri,rhs in eqs}
    assert wanted=={row for row in joint.rows if row[0].bit_count()==3}
    if witness:
        value = tuple(witness[abs(i)-1]^(i<0) for i in labels[1:])
        assert all(any(value[abs(v)-1]==(v>0) for v in c) for c in rows)
        assert all(sum(value[x-1] for x in edge)%2==rhs for edge,rhs in eqs)
    print("side, bad, full service, original primaries and rows, recovered groups",
          side,bad,received,N,len(rows),len(joint.groups),flush=True)


if __name__=="__main__":
    compare()
    for bad in (False,True):
        test(3,bad,received=True)
        test(4,bad,received=False)
