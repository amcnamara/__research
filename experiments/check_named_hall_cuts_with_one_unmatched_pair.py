"""Verify original permission words, the paid gates and every branch of the paired lower."""

from collections import Counter
from itertools import combinations, permutations
from math import comb
from random import Random

from check_named_hall_cliques_on_positive_cross_permissions import catalogue, read
from check_shared_negations_on_matching_products import pack
from clique_permissions_on_a_three_occurrence_cover import PermissionHost
from graphic_nullity_gates_for_bipartite_matching_witnesses import GateList
from joint_certificates_on_fixed_bipartite_hosts import fixed_host_certificates
from located_permissions_in_matching_and_clique_circuits import installed_matching
from naming_hall_cliques_on_positive_cross_permissions import hall_clique
from naming_hall_cuts_with_one_unmatched_pair import installed_cut, unnamed_cut, zero_gated_native


def pairs_at(n):
    cols = list(range(n))
    Random(2026+n).shuffle(cols)
    return tuple(zip(range(n-1), cols))


def word(n, pairs, left):
    free_row, = set(range(n))-{i for i,_ in pairs}
    free_col, = set(range(n))-{j for _,j in pairs}
    return (1 << free_row) | (1 << (n+free_col)) | sum(
        1 << (i if left >> k & 1 else n+j) for k,(i,j) in enumerate(pairs))


def legal(n, y, w):
    rows = w & ((1 << n)-1)
    cols = w >> n
    return (w.bit_count() == n+1 and w >> (2*n) == 0 and
            all(not cols & ~(y >> (n*i)) for i in range(n) if rows >> i & 1))


def dual_old_decision(n, pairs, cells):
    previous, output = installed_matching(n, pairs)
    c = GateList(len(cells))
    optional = dict((e,i) for i,e in enumerate(cells))
    wires = [optional.get(e, c.zero) for e in range(n*n)]
    dual = {0:1, 1:0, 8:14, 14:8}
    for table, parents in previous.gates:
        wires.append(c.gate(dual[table], tuple(wires[p] for p in parents)))
    return c, wires[output]


def full_matchings(n):
    return [sum(1 << (i*n+j) for i,j in enumerate(pi)) for pi in permutations(range(n))]


def enumerate_face(n, pairs):
    cut = installed_cut(n, pairs)
    blind = unnamed_cut(n)
    dense = hall_clique(n)
    fixed = sum(1 << (i*n+j) for i,j in pairs)
    full = (1 << (n*n))-1
    generic = fixed_host_certificates(n, full, fixed_missing=fixed)
    assert generic.optional == cut.cells
    old, out = dual_old_decision(n, pairs, cut.cells)
    arrays = [cut, blind, dense, generic.program]
    nvars = len(cut.cells)
    assert nvars == n*n-n+1
    assert len(cut.circuit.inversions) == len(blind.circuit.inversions) == (n-1).bit_length()
    assert all(g > cut.decision for g in cut.circuit.inversions) and not old.inversions
    outcomes = Counter()
    choices = [word(n, pairs, left) for left in range(1 << (n-1))]
    permutations_ = full_matchings(n)
    rects = catalogue(n)
    checks = 0
    for start in range(0, 1 << nvars, 512):
        keys = range(start, min(start+512,1 << nvars))
        cube = (1 << len(keys))-1
        compact = pack(keys, nvars)
        raw = [0]*(n*n)
        for i, e in enumerate(cut.cells):
            raw[e] = compact[i]
        result = [p.circuit.evaluate(inp, cube) for p,inp in zip(arrays, (compact,raw,raw,compact))]
        decision = old.evaluate(compact,cube)[out]
        assert decision == result[0][cut.decision] == result[1][blind.decision]
        for j in range(len(keys)):
            y = read(range(n*n),raw,j)
            words = {w for support,w in rects if not support & ~y}
            assert words == {w for w in choices if legal(n,y,w)}
            assert bool(words) == bool(decision >> j & 1) == all(y & m for m in permutations_)
            named = [read([w[0] for w in p.vertices],vals,j) for p,vals in zip(arrays,result)]
            assert named[0] == named[1]
            if words:
                assert all(w in words for w in named)
            else:
                assert named == [0]*len(arrays)
            for p, vals in zip(arrays[:2],result):
                inv = read([w[1] for w in p.vertices],vals,j)
                assert inv == (((1 << (2*n))-1)^named[0] if words else 0)
            outcomes[len(words)] += 1
            checks += 1
    print('Installed pairs, optional bits, true menu sizes, gate counts (cut/blind/dense/fixed joint/old decision)',
          n, pairs, nvars, sorted(outcomes.items()), [(len(p.circuit.ops),len(p.circuit.inversions))
          for p in arrays]+[(len(old.ops),0)], flush=True)
    return checks


def all_tie_steps(n):
    pairs = pairs_at(n)
    holes = sum(1 << (i*n+j) for i,j in pairs)
    free_row, = set(range(n))-{i for i,_ in pairs}
    free_col, = set(range(n))-{j for _,j in pairs}
    count = 0
    for depth in range(n-1):
        i,j = pairs[depth]
        for prefix in range(1 << depth):
            y = ((1 << (n*n))-1)^holes
            for k,(r,c) in enumerate(pairs[:depth]):
                e = free_row*n+c if prefix >> k & 1 else r*n+free_col
                y ^= 1 << e
            for suffix in range(1 << (n-1-depth)):
                left = prefix | (suffix << depth)
                before = word(n,pairs,left)
                assert legal(n,y,before)
                e = i*n+free_col if left >> depth & 1 else free_row*n+j
                lower = y ^ (1 << e)
                assert not lower & ~y and not legal(n,lower,before)
                assert legal(n,lower,word(n,pairs,left ^ (1 << depth)))
                count += 1
    assert count == (n-1)*(1 << (n-1))
    return count


def compare_unlocated(n):
    p = unnamed_cut(n)
    matchings = full_matchings(n)
    near = {m ^ (1 << e) for m in matchings for e in range(n*n) if m >> e & 1}
    counts = Counter()
    # Rank n and n−1 are the specified union of faces. Test also the lower-rank boundary.
    for start in range(0, 1 << (n*n), 512):
        graphs = range(start,min(start+512,1 << (n*n)))
        vals = p.circuit.evaluate(pack(graphs,n*n),(1 << len(graphs))-1)
        for j, y in enumerate(graphs):
            w = read([v[0] for v in p.vertices],vals,j)
            decision = vals[p.decision] >> j & 1
            if any(not y & m for m in matchings):
                assert w == decision == 0
                counts['perfect'] += 1
            elif any(not y & m for m in near):
                assert decision and legal(n,y,w)
                counts['one missing'] += 1
            else:
                assert decision and not legal(n,y,w)
                counts['outside promise'] += 1
    print('Unnamed inputs at each matching-rank boundary',n,dict(counts),flush=True)


def coverage(n):
    rects = catalogue(n)
    # Each minimal positive graph (one rectangle) has a unique word and rank n−1 outside it.
    hist = Counter((w & ((1<<n)-1)).bit_count() for _, w in rects)
    for row in range(n):
        for col in range(n):
            other_rows = [i for i in range(n) if i != row]
            for mates in permutations(j for j in range(n) if j != col):
                pairs = tuple(zip(other_rows,mates))
                words = {word(n,pairs,mask) for mask in range(1 << (n-1))}
                got = Counter((w & ((1<<n)-1)).bit_count() for _,w in rects if w in words)
                assert all(got[r] == comb(n-1,r-1) for r in range(1,n+1))
    bound = max((hist[r]+comb(n-1,r-1)-1)//comb(n-1,r-1) for r in hist)
    return bound


def acquisition_control(n):
    right = [(i,i) for i in range(1,n)]
    wrong = [(i,i) for i in range(n-1)]
    true_graph = sum(1 << (n*i) for i in range(n))
    reports = []
    for matching in (right, wrong):
        p = installed_cut(n,matching)
        vals = p.circuit.evaluate([true_graph >> e & 1 for e in p.cells],1)
        reports.append(read([v[0] for v in p.vertices],vals,0))
    p = unnamed_cut(n)
    vals = p.circuit.evaluate([true_graph >> e & 1 for e in p.cells],1)
    reports.append(read([v[0] for v in p.vertices],vals,0))
    assert reports[0] == reports[2] == (1 << (n+1))-1 and reports[1] == 0
    print('Column rectangle on original input, proper/guessed/unnamed reports',true_graph,reports)


def growing(n):
    rng = Random(n+710)
    pairs = pairs_at(n)
    fixed = sum(1 << (i*n+j) for i,j in pairs)
    c = installed_cut(n,pairs)
    batch = []
    for _ in range(64):
        w = word(n,pairs,rng.getrandbits(n-1))
        required = sum(1 << (n*i+j) for i in range(n) for j in range(n)
                       if (w >> i & 1) and (w >> (n+j) & 1))
        batch.append((rng.getrandbits(n*n) & ~fixed) | required)
        pi = list(range(n))
        rng.shuffle(pi)
        matched = sum(1 << (i*n+j) for i,j in enumerate(pi))
        batch.append(rng.getrandbits(n*n) & ~(fixed | matched))
    vals = c.circuit.evaluate([sum((g >> e & 1) << j for j,g in enumerate(batch)) for e in c.cells],
                              (1 << len(batch))-1)
    for j,g in enumerate(batch):
        w = read([v[0] for v in c.vertices],vals,j)
        assert legal(n,g,w) if j % 2 == 0 else w == 0
    print('Growing dense face: side, optional bits, gates, NOTs, tested named reports',
          n,len(c.cells),len(c.circuit.ops),len(c.circuit.inversions),len(batch),flush=True)


def native(n):
    pairs = pairs_at(n)
    cut = installed_cut(n,pairs)
    fixed = sum(1 << (i*n+j) for i,j in pairs)
    full = ((1 << (n*n))-1)^fixed
    terminal, = set(range(n))-{j for _,j in pairs}
    source, = set(range(n))-{i for i,_ in pairs}
    r,c = pairs[0]
    near = full ^ (1 << (source*n+c))
    failed = near ^ (1 << (r*n+terminal))
    gs = [full, near, failed, 0]
    if len(pairs)>1:
        gs.append(near ^ (1 << (r*n+pairs[1][1])))
    bits = [sum((g >> e & 1) << j for j,g in enumerate(gs)) for e in cut.cells]
    for isolates in (1,2):
        p = installed_cut(n,pairs)
        host = PermissionHost(2*n+isolates,n+1)
        prior = len(p.circuit.ops)
        wires = zero_gated_native(p,host)
        assert len(p.circuit.inversions) == (n-1).bit_length()
        vals = p.circuit.evaluate(bits,(1 << len(gs))-1)
        scores = []
        for j,g in enumerate(gs):
            w = read([pair[0] for pair in p.vertices],vals,j)
            raw = bytearray((vals[wire] >> j)&1 for wire in wires)
            if j in (2,3):
                assert not w and not any(raw)
                continue
            chosen = {i+1 for i in range(2*n) if w >> i & 1}
            assert legal(n,g,w) and raw == host.lift(chosen) + bytearray(3*len(host.permissions))
            edges = [int(b<2*n and (a//n == b//n or (g >> (n*a+b-n)) & 1))
                     for a,b in combinations(range(2*n+isolates),2)]
            suffix = list(host.printed_permissions(edges))
            for block in (host.clauses,suffix):
                assert all(any(raw[abs(lit)] == (lit>0) for lit in row) for row in block)
            scores.append((g,w,len(host.clauses)+len(suffix)))
        print('Original signed print, core and complete entries, physical names, positive words and clauses',
              2*n+isolates,prior,len(p.circuit.ops),len(wires)-1,scores,flush=True)


if __name__ == '__main__':
    for side in range(1,5):
        enumerate_face(side,pairs_at(side))
    print('Every permitted next reported choice on the paired lower',[(n,all_tie_steps(n)) for n in range(2,10)])
    compare_unlocated(4)
    print('Shore-specific lower on the number of public matchings', [(n,coverage(n)) for n in (3,4,5)])
    acquisition_control(4)
    growing(17)
    native(4)
