"""Common-anchor comparison with a constant true source count.

A trial receives only proper signed rows. In particular, the anchor,
switches and correspondence names are all absent from its inputs.
"""

from collections import Counter
from itertools import combinations,product
from random import Random

import networkx as nx

from checking_equal_switch_closures_on_two_correspondence_graphs import lift
from reading_both_capacity_trials_at_a_hidden_switch import inspect
from real_capacity_from_signed_selector_scopes import restrict,windows


def instance(g,r,k,seed,bits,bad=()):
    rng = Random(seed)
    rows = [tuple(-i if x else i for i,x in enumerate(v,1))
            for v in product((0,1),repeat=3) if any(v)]
    anchor = 4,5,6
    rows.append(anchor)
    z = 1
    rows.extend((-i,-j,z) for i,j in combinations(anchor,2))
    count = 6
    switches = []
    for t in range(len(bits)):
        count += 1
        s = count
        switches.append(s)
        for active,good in ((s,t not in bad),(-s,False)):
            sites = {}
            for i in product(sorted(g),range(r),range(k)):
                a,b,c,y = range(count+1,count+5)
                count += 4
                colors = [a,b,c]
                rng.shuffle(colors)
                sites[i] = colors
                rows.extend([(-active,a,y),(-y,b,c),(-y,active,z),(-y,-a,z)])
                rows.extend((active,-j,z) for j in (a,b,c))
                rows.extend((-j,-w,z) for j,w in combinations((a,b,c),2))
            for i,j,offset in lift(g,r,k,good):
                for a in range(3):
                    rows.append((-sites[i][a],-sites[j][(a+offset)%3],z))
            for x,y in zip(sites[min(sites)],anchor):
                rows.append((-x,y,z))
    tags = list(range(1,count+1))
    rng.shuffle(tags)
    rename = {i:x*rng.choice((-1,1)) for i,x in enumerate(tags,1)}
    for i,sign in zip(switches,bits):
        rename[i]=abs(rename[i])*(1 if sign else -1)
    printed = [tuple(rng.sample([rename[abs(x)]*(1 if x>0 else -1) for x in c],3))
               for c in rows]
    rng.shuffle(printed)
    return printed,[abs(rename[i]) for i in switches]


def probe(clauses,j,b,certificate=inspect):
    view = restrict(clauses,{j:b})
    if view is None:
        return ("units",),[]
    pins,left = view
    result = windows(left)
    if result is None:
        return ("parity",),[]
    g,_ = result
    g.remove_nodes_from(list(nx.isolates(g)))
    if not g or not nx.is_connected(g):
        return ("outside",),[]
    # Every exposed scope must be wholly inside or wholly outside the
    # tested graph. Otherwise an independent set need not hit the bound.
    if any(len(t.intersection(g)) not in (0,3) for t in result[1]):
        return ("outside",),[]
    decision,hits = certificate(g)
    partial = []
    for h in hits:
        assignment = {j:b}
        for i in g:
            assignment[abs(i)] = int((i>0)==(i in h))
        partial.append(assignment)
    return (decision,len(pins),len(left),len(g)),partial


def recover(rows,certificate=inspect):
    start = restrict(rows,{})
    if start is None:
        return "impossible",[],[]
    counts = Counter(abs(i) for row in start[1] for i in row)
    receipts,alternatives = [],[]
    denied = ("strict","units","parity")
    for j in sorted(counts):
        if counts[j]!=max(counts.values()):
            continue
        trial = [probe(rows,j,b,certificate) for b in (0,1)]
        receipts.append((j,trial[0][0],trial[1][0]))
        possible = [b for b in (0,1) if trial[b][0][0] not in denied]
        if not possible:
            return "impossible",[],receipts
        if len(possible)==1 and trial[possible[0]][1]:
            alternatives.append(trial[possible[0]][1])
    if not alternatives:
        return "outside",[],receipts
    found = []
    for root in alternatives[0]:
        state = restrict(rows,root)
        for choices in alternatives[1:]:
            if state is None:
                break
            next_state = None
            for more in choices:
                if any(state[0].get(i,x)!=x for i,x in more.items()):
                    continue
                next_state = restrict(rows,{**state[0],**more})
                if next_state is not None:
                    break
            state = next_state
        if state is None or state[1]:
            continue
        word = {abs(j):state[0].get(abs(j),0) for c in rows for j in c}
        if all(any(word[abs(i)]==int(i>0) for i in c) for c in rows):
            found.append(word)
    return ("verified" if found else "outside"),found,receipts


def run():
    g = nx.Graph(nx.paley_graph(13))
    for seed,bits,bad in [(711,(0,1),()),(712,(1,0),()),(713,(0,0),(1,))]:
        rows,names = instance(g,4,7,seed,bits,bad)
        status,words,receipt = recover(rows)
        print(seed,len(rows),names,status,len(words),receipt,flush=True)
        assert all(a[1:]==b[1:] and a[0] in ("strict","equality")
                   and b[0] in ("strict","equality") for _,a,b in receipt)
        if bad:
            assert status=="impossible"
        else:
            assert status=="verified" and len(words)==3
            assert len({tuple(sorted(w.items())) for w in words})==3
            assert all(tuple(w[i] for i in names)==bits for w in words)


if __name__=="__main__":
    run()
