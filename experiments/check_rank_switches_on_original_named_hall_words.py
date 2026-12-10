"""Trace both stopping cases and score complete named words across actual missing ranks."""

from hashlib import sha256
from itertools import combinations, product

import networkx as nx
import numpy as np

from check_hall_menus_after_spending_the_last_padding_pair import (
    bits, edge_bit, feasible, inputs, named, pre_root, reference,
)
from check_the_thirty_third_hall_run_on_numbered_permissions import OriginalRows
from clique_permissions_on_a_three_occurrence_cover import PermissionHost
from hall_words_with_two_public_unmatched_pairs import two_deficit_cut
from naming_hall_cuts_with_one_unmatched_pair import zero_gated_native
from packed_words_on_fixed_half_clique_permissions import packed_native_word


def rank_word(n,y):
    """Find the union of genuinely exposable rows by independent matching searches."""
    graph = nx.Graph()
    graph.add_nodes_from(range(2*n))
    graph.add_edges_from((i,n+j) for i in range(n) for j in range(n) if not y & edge_bit(n,i,j))
    left = set(range(n))
    def rank(h,rows):
        return len(nx.bipartite.maximum_matching(h,top_nodes=rows))//2
    size = rank(graph,left)
    if size == n:
        return 0,0
    exposed = [i for i in range(n)
               if rank(graph.subgraph(set(graph)-{i}),left-{i}) == size]
    cols = [j for j in range(n) if all(y & edge_bit(n,i,j) for i in exposed)]
    d = n-size
    return sum(1 << i for i in exposed[d-1:])+sum(1 << (n+j) for j in cols),d


def valid(n,y,w):
    return (w.bit_count() == n+1 and
            all(y & edge_bit(n,i,j) for i in bits(w & ((1 << n)-1)) for j in bits(w >> n)))


def trajectory(n, *, omit_last=False, compare_circuit=True):
    p = n-2
    pairs = tuple((i,i) for i in range(p))
    charges = [None]*p
    terminals = (p,p+1,n+p,n+p+1)
    contacts = [[edge_bit(n,p,i),edge_bit(n,p+1,i),edge_bit(n,i,p),edge_bit(n,i,p+1)] for i in range(p)]
    masks, labels, gaps = [], [], []
    def append(y):
        assert not masks or (not y & ~masks[-1] and (masks[-1]^y).bit_count() == 1)
        w,d = rank_word(n,y)
        if omit_last:
            # A legal alternate tie strategy uses four terminals and omits the final fresh pair.
            candidates = [name for name,_ in feasible(n,y)]
            if d == 2 and charges.count(None) == 1:
                i = charges.index(None)
                candidates = [name for name in candidates if not name & ((1 << i) | (1 << (n+i)))]
            w = candidates[(len(masks)+y)%len(candidates)]
        assert valid(n,y,w)
        masks.append(y)
        labels.append(w)
        gaps.append(d)
    def hit(edge):
        i,j = divmod(edge.bit_length()-1,n)
        return bool(labels[-1] & (1 << i) and labels[-1] & (1 << (n+j)))
    def erase(edge, *, forced=True):
        assert masks[-1] & edge and (not forced or hit(edge))
        append(masks[-1]^edge)
        if forced:
            assert labels[-2] != labels[-1] and not valid(n,masks[-1],labels[-2])
    append(pre_root(n,charges))
    while any(v is None for v in charges):
        available = [(charges.count(v),v,i,edge) for i,a in enumerate(charges) if a is None
                     for v,edge in enumerate(contacts[i]) if hit(edge)]
        if not available:
            assert charges.count(None) == 1 and all(labels[-1] >> t & 1 for t in terminals)
            break
        _,v,i,edge = min(available)
        charges[i] = v
        erase(edge)
    g = charges.count(None)
    def score(pair):
        r,c = pair
        h = hit(edge_bit(n,p+r,p+c-2))
        return charges.count(r)+charges.count(c)+h, h
    r,c = max(product(range(2),range(2,4)),key=score)
    score_at_switch,h = score((r,c))
    switch = len(masks)
    erase(edge_bit(n,p+r,p+c-2),forced=h)
    assert all(d == 2 for d in gaps[:switch]) and gaps[-1] == 1
    spent = set()
    pinned = False
    while True:
        omitted, = [v for v in (r,c) if not labels[-1] >> terminals[v] & 1]
        available = [i for i,v in enumerate(charges) if v == omitted and i not in spent]
        if available:
            i = available[0]
            # Try the actual four signed contact permissions and retain both old omissions.
            def viable(y,v):
                old = [t for j,t in enumerate(terminals) if j != v]
                for pad in (i,n+i):
                    subset = (*old,pad)
                    if all(y & edge_bit(n,a,b-n) for a in subset if a < n for b in subset if b >= n):
                        return True
                return False
            # Once the opposite group has been pinned, only the current omission is required.
            required = (omitted,) if pinned else (r,c)
            edge = next(e for e in contacts[i] if masks[-1] & e and hit(e)
                        and all(viable(masks[-1]^e,v) for v in required))
            spent.add(i)
            erase(edge)
        elif not pinned:
            other = c if omitted == r else r
            edge = edge_bit(n,p+(1-r),p+c-2) if other == c else edge_bit(n,p+r,p+(3-c))
            erase(edge)
            pinned = True
        else:
            break
    assert len(spent) == charges.count(r)+charges.count(c)
    for i,v in enumerate(charges):
        if v is None:
            erase(next(e for e in contacts[i] if hit(e)))
    runs = 1+sum(a!=b for a,b in zip(labels,labels[1:]))
    assert runs >= n+score_at_switch >= 3*n//2 and set(gaps[switch:]) == {1}
    if compare_circuit:
        assert not omit_last
        program = two_deficit_cut(n,pairs)
        assert labels == [word[0] for word,yes in named(program,masks) if yes]
        print('emitted graph circuit',n,len(program.circuit.ops),len(program.circuit.inversions),flush=True)
    print('trajectory',n,'untouched pairs at switch',g,'core hit',h,'positive runs',runs,
          'actual changing core masks',hex(masks[switch-1]),hex(masks[switch]),flush=True)
    return masks,labels,switch


def permissions(n,y,vertices):
    return [int(j < 2*n and (j < n or i >= n or bool(y & edge_bit(n,i,j-n))))
            for i,j in combinations(range(vertices),2)]


def original_outputs(n,isolates,masks):
    p = n-2
    program = two_deficit_cut(n,tuple((i,i) for i in range(p)))
    vertices = 2*n+isolates
    host = PermissionHost(vertices,n+1)
    wires = zero_gated_native(program,host)
    vals = program.circuit.evaluate(inputs(program,masks),(1 << len(masks))-1)
    body = np.asarray(host.clauses,dtype='<i4')
    digest = sha256(body.tobytes())
    previous = None
    previous_shape = None
    outputs = []
    for t,y in enumerate(masks):
        selected,d = rank_word(n,y)
        if n <= 4:
            assert (selected,d) == reference(n,y)
        signed = permissions(n,y,vertices)
        tail = np.asarray(list(host.printed_permissions(signed)),dtype='<i4')
        bits_ = np.fromiter(((vals[w] >> t) & 1 for w in wires),dtype=np.uint8,count=len(wires))
        if not d:
            assert not np.any(bits_)
            continue
        assert valid(n,y,selected) and bits_.size == 1+int(abs(tail).max())
        assert bytes(bits_) == host.lift({1+i for i in bits(selected)})+bytes(3*len(host.permissions))
        def failed(rows, word):
            return np.flatnonzero(~np.any(word[np.abs(rows)] ^ (rows < 0),axis=1).astype(bool))
        for start in range(0,len(body),65536):
            assert not failed(body[start:start+65536],bits_).size
        assert not failed(tail,bits_).size
        stale = []
        if previous is not None:
            # The entire fixed body already passed for the previous complete word.
            stale = (failed(tail,previous)+len(body)+1).tolist()
            was_legal = valid(n,y,previous_shape)
            assert bool(stale) != was_legal
        signature = digest.copy()
        signature.update(tail.tobytes())
        outputs.append((y,d,selected,len(bits_)-1,len(body)+len(tail),stale,
                        signature.hexdigest(),sha256(bits_.tobytes()).hexdigest()))
        previous,previous_shape = bits_,selected
    print('original numbered words',n,isolates,outputs,flush=True)
    return outputs


def thirty_third_run(masks,labels):
    """Restore the large printer from the actual named gates with the signed packed constructor."""
    n, vertices = 22, 46
    starts = [0]+[i for i in range(1,len(masks)) if labels[i-1] != labels[i]]
    assert len(starts) >= 33
    index = starts[32]
    layout = OriginalRows(vertices)
    edges = tuple(combinations(range(vertices),2))
    previous = None
    for i in (index-1,index):
        allowed = np.asarray(permissions(n,masks[i],vertices),dtype=np.uint8)
        denied = {edge for edge,v in zip(edges,allowed,strict=True) if not v}
        word,total,grouped = packed_native_word(vertices,bits(labels[i]),denied)
        data = np.zeros(word.sites+1,dtype=np.uint8)
        packed = np.frombuffer(word.first+word.reps,dtype=np.uint8)
        data[1:1+8*len(packed)] = np.unpackbits(packed,bitorder='little')
        assert total == layout.rows and sum(layout.costs(data,allowed)) == grouped == 0
        if previous is not None:
            wrong = layout.costs(previous,allowed)
            assert sum(wrong) == wrong[-1] == 1
            changed, = np.flatnonzero(allowed != last_allowed)
            print('side 22 previous word fails at original clause',int(total-8*(len(edges)-1-changed)),
                  'edge',edges[changed],flush=True)
        print('side 22 complete word; named mask, bit count, row count and SHA256',hex(labels[i]),
              word.sites,total,sha256(data.tobytes()).hexdigest(),flush=True)
        previous,last_allowed = data,allowed


if __name__ == '__main__':
    six,selected,index = trajectory(6)
    trajectory(6,omit_last=True,compare_circuit=False)
    for side in (7,12):
        trajectory(side)
    large,words,_ = trajectory(22)
    thirty_third_run(large,words)
    for padding in (1,2):
        inputs_ = original_outputs(4,padding,[65502,32734,61138,0])
        assert [x[2] for x in inputs_] == [248,244,236] and len(inputs_[1][5]) == 1
    starts = [i for i in range(1,len(six)) if not valid(6,six[i],selected[i-1])]
    ninth = starts[7]
    original_outputs(6,2,[six[index-1],six[index]])
    actual = original_outputs(6,1,[six[ninth-1],six[ninth]])
    assert len(actual[1][5]) == 1
