"""Check all ranks and true physical words with two missing pairs left uninstalled."""

from collections import Counter
from itertools import combinations, product
from random import Random

from check_named_hall_cliques_on_positive_cross_permissions import catalogue, deletion_game, read
from check_named_hall_cuts_with_one_unmatched_pair import legal
from check_shared_negations_on_matching_products import pack
from clique_permissions_on_a_three_occurrence_cover import PermissionHost
from fair_coin_circuits_for_named_matching_witnesses import compile_by_rank
from hall_words_with_two_public_unmatched_pairs import two_deficit_cut
from naming_hall_cliques_on_positive_cross_permissions import hall_clique
from naming_hall_cuts_with_one_unmatched_pair import installed_cut, unnamed_cut, zero_gated_native


def rank(n,y,skip=None):
    partner = {}
    def place(i, seen):
        for j in range(n):
            if j in seen or y >> (i*n+j) & 1:
                continue
            seen.add(j)
            if j not in partner or place(partner[j],seen):
                partner[j] = i
                return True
        return False
    return sum(place(i,set()) for i in range(n) if i != skip)


def expected_word(n,y):
    size = rank(n,y)
    if size == n:
        return 0, 0
    a = [i for i in range(n) if rank(n,y,i) == size]
    b = [j for j in range(n) if all(y >> (n*i+j) & 1 for i in a)]
    d = n-size
    assert len(a)+len(b) == n+d and len(a) >= d
    return sum(1 << i for i in a[d-1:]) | sum(1 << (n+j) for j in b), d


def all_inputs(n, pairs, extra):
    p = two_deficit_cut(n,pairs)
    guesses = [installed_cut(n,(*pairs,(i,j))) for i in range(n) for j in range(n)
               if all(i != r and j != c for r,c in pairs)]
    guessed = installed_cut(n,(*pairs,extra))
    blind = unnamed_cut(n)
    dense = hall_clique(n)
    outputs = (p,guessed,blind,dense)
    rects = catalogue(n)
    stats = Counter()
    samples = {}
    no_extension = Counter()
    for start in range(0,1 << len(p.cells),512):
        keys = range(start,min(start+512,1 << len(p.cells)))
        compact = pack(keys,len(p.cells))
        raw = [0]*(n*n)
        for i,e in enumerate(p.cells):
            raw[e] = compact[i]
        vals = [q.circuit.evaluate(inputs,(1 << len(keys))-1) for q,inputs in
                zip(outputs,(compact,[raw[e] for e in guessed.cells],raw,raw))]
        possible = 0
        for guess in guesses:
            gv = guess.circuit.evaluate([raw[e] for e in guess.cells],(1 << len(keys))-1)
            possible |= gv[guess.decision]
        for j in range(len(keys)):
            y = read(range(n*n),raw,j)
            w,d = expected_word(n,y)
            menu = {word for needed,word in rects if not needed & ~y}
            got, guess, unnamed, prior = [read([v[0] for v in q.vertices],value,j)
                                         for q,value in zip(outputs,vals)]
            assert got == w and bool(menu) == bool(d) == bool(vals[0][p.decision] >> j & 1)
            if d:
                assert got in menu and prior in menu and (not guess or guess in menu)
                assert read([v[1] for v in p.vertices],vals[0],j) == (1 << (2*n))-1-w
            else:
                assert read([v[1] for v in p.vertices],vals[0],j) == prior == guess == 0
            assert (unnamed == got) if d <= 1 else unnamed not in menu
            if d and not possible >> j & 1:
                no_extension[d] += 1
            stats[d, bool(guess)] += 1
            samples.setdefault((d,bool(guess)),(y,got))
    assert len(p.circuit.inversions) == (2*n-2).bit_length()
    print('Independent raw face, entries/NOTs, counts by deficit and guessed-pair success, first witnesses',
          n,pairs,len(p.cells),len(p.circuit.ops),len(p.circuit.inversions),sorted(stats.items()),
          sorted(samples.items()),'missed even by all four',dict(no_extension),flush=True)


def side_three_exact():
    # The fixed missing pair is cell zero. These are the nine possible raw named words at top.
    priority = [54,60,39,23,53,46,58,30,51]
    edges = {w: needed for needed,w in catalogue(3)}
    v,menu = deletion_game(3, all_prices=True)
    assert v[510] == 4 and set(priority) == set(menu[510])
    labels, runs = [], []
    for key in range(256):
        y = key << 1
        w = next((name for name in priority if not edges[name] & ~y),0)
        labels.append(w)
        lower = [key^(1 << i) for i in range(8) if key >> i & 1 and labels[key^(1 << i)]]
        runs.append(max([int(bool(w))]+[runs[h]+(labels[h]!=w) for h in lower]))
    assert runs[-1] == max(runs) == 4
    circuit, outputs, levels, comparisons = compile_by_rank(8,6,[max(0,r-1) for r in runs],labels)
    assert levels == 4 and sum(len(ports)==1 and table==1 for table,ports in circuit.gates)==2
    vals = circuit.evaluate(pack(range(256),8),(1<<256)-1)
    assert labels == [read(outputs,vals,i) for i in range(256)]
    print('Sharp side-three alternative: entry count, positive runs, raw-cover comparisons',
          len(circuit.gates),levels,comparisons,flush=True)


def pad_graph(k, states):
    n = 4+k
    y = ((1 << (n*n))-1) ^ 1 ^ (1 << (n+1))
    for h,state in enumerate(states):
        i = 4+h
        y ^= 1 << (n*i+i)
        if state == 1:  # Only the row can be kept.
            y &= ~sum(1 << (n*j+i) for j in range(4))
        elif state == 2:  # Only the column can be kept.
            y &= ~sum(1 << (n*i+j) for j in range(4))
    return y


def full_word(n,core,take):
    w = (core & 15) | ((core >> 4) << n)
    for i,s in enumerate(take):
        if s:
            w |= 1 << (4+i if s == 1 else n+4+i)
    return w


def padded_options(k):
    n = 4+k
    root = 0xffff ^ 1 ^ (1 << 5)
    old = [w for w in range(256) if 5 <= w.bit_count() <= 6 and
           all(not (w >> 4) & ~(root >> (4*i)) for i in range(4) if w >> i & 1)]
    source = next(w for w in old if w.bit_count() == 5)
    all_takes = list(product(range(3), repeat=k))
    counts = Counter()
    for states in all_takes:
        free = [i for i,s in enumerate(states) if not s]
        if len(free) < 2:
            continue
        y = pad_graph(k,states)
        for take in all_takes:
            if sum(v==0 for v in take)>1 or any(s and v and s!=v for s,v in zip(states,take)):
                continue
            for old_word in old:
                w = full_word(n,old_word,take)
                if w.bit_count() != n+1:
                    continue
                assert legal(n,y,w)
                active = [i for i in free if take[i]]
                assert active
                counts['overfull old' if old_word.bit_count()==6 else 'five old'] += 1
                for i in active:
                    after = list(states)
                    after[i] = 3-take[i]
                    lower = pad_graph(k,after)
                    assert not lower & ~y and (y^lower).bit_count() == 4 and not legal(n,lower,w)
                    witness = full_word(n,source,[s or 1 for s in after])
                    assert legal(n,lower,witness)
                    counts['killed extensions'] += 1
    print('Padded selected words, overfull cases and every allowed next charged move',k,dict(counts),flush=True)


def old_prices():
    prices, _ = deletion_game(4,all_prices=True)
    twice = [0xffff ^ (1 << i) ^ (1 << j) for i,j in combinations(range(16),2)
             if i//4 != j//4 and i%4 != j%4]
    assert len(twice) == 72 and all(prices[g]==6 for g in twice)
    return len(twice)


def growing(n):
    pairs = tuple((i,i) for i in range(n-2))
    p = two_deficit_cut(n,pairs)
    full = (1 << (n*n))-1
    rng = Random(805+n)
    graphs = []
    for _ in range(12):
        for d in (0,1,2):
            # Keep d columns isolated. Explicit diagonal edges give the complementary lower rank.
            cols = [j for j in range(n-d)]
            eligible = sum(1 << (n*i+j) for i in range(n) for j in cols)
            x = (rng.getrandbits(n*n) & eligible) | sum(1 << (n*i+i) for i in cols)
            graphs.append(full^x)
    vals = p.circuit.evaluate([sum((y >> e & 1) << j for j,y in enumerate(graphs)) for e in p.cells],
                              (1 << len(graphs))-1)
    for i,y in enumerate(graphs):
        w,d = expected_word(n,y)
        assert d == i%3 and read([q[0] for q in p.vertices],vals,i) == w
    print('Growing dyadic face: side, raw bits, gate entries, actual NOTs, original masks',
          n,len(p.cells),len(p.circuit.ops),len(p.circuit.inversions),len(graphs),flush=True)


def bottleneck(n):
    p = n-2
    missing = sum(1 << (n*i+i) for i in range(p))
    missing |= sum(1 << (n*i) | 1 << i for i in (p,p+1))
    y = ((1 << (n*n))-1)^missing
    assert rank(n,y) == n-1
    assert all(rank(n,y & ~(1 << (i*n+j))) == n for i in (p,p+1) for j in (p,p+1))
    return y


def spent_edge(n, pair, old_vertex):
    # The two old rows have indices 0,1 in the tally, the two old columns 2,3.
    p = n-2
    if old_vertex < 2:
        return n*(p+old_vertex)+pair
    return n*pair+(p+old_vertex-2)


def old_edges_at(n,v):
    p = n-2
    if v < 2:
        return sum(1 << (n*(p+v)+j) for j in (p,p+1))
    return sum(1 << (n*i+p+v-2) for i in (p,p+1))


def all_switches(n):
    p = n-2
    full = ((1 << (n*n))-1)^sum(1 << (n*i+i) for i in range(p))
    names = [sum(1 << i for i in subset) for subset in combinations(range(2*n), n+1)]
    counts = Counter()
    for charged in product(range(-1,4),repeat=p):
        free = [i for i,v in enumerate(charged) if v < 0]
        if not free:
            continue
        y = full ^ sum(1 << spent_edge(n,i,v) for i,v in enumerate(charged) if v >= 0)
        if len(free) >= 2:
            for w in names:
                if not legal(n,y,w):
                    continue
                hits = [spent_edge(n,i,v) for i in free for v in range(4)
                        if not legal(n,y ^ (1 << spent_edge(n,i,v)),w)]
                assert hits and all(rank(n,y ^ (1 << e)) < n for e in hits)
                counts['permitted first-phase hits'] += len(hits)
        else:
            m = max(charged.count(v) for v in range(4))
            for v in range(4):
                if charged.count(v) != m:
                    continue
                z = y & ~old_edges_at(n,v)
                words = [w for w in names if legal(n,z,w)]
                assert len(words) == 1 << (m+1) and rank(n,z) == n-1
                released = free + [i for i,u in enumerate(charged) if u == v]
                for i in released:
                    assert {w >> i & 1 for w in words} == {0,1}
                counts['normalized terminal menus'] += 1
                counts['post-switch words'] += len(words)
    print('All original reports around the busiest-terminal switch', n, dict(counts),flush=True)


def revisit_chain(n, emit):
    p = n-2
    full = ((1 << (n*n))-1)^sum(1 << (n*i+i) for i in range(p))
    g = full
    graphs, reports = [g], [expected_word(n,g)[0]]
    fixed = {}
    tally = Counter()
    for _ in range(p-1):
        w = reports[-1]
        choices = []
        for i in range(p):
            if i in fixed:
                continue
            for v in range(4):
                edge = spent_edge(n,i,v)
                if not legal(n,g ^ (1 << edge),w):
                    choices.append((tally[v],v,i,edge))
        _,v,i,e = min(choices)
        fixed[i] = v
        tally[v] += 1
        g ^= 1 << e
        graphs.append(g)
        reports.append(expected_word(n,g)[0])
        assert reports[-1] and reports[-1] != w
    busy = max(range(4), key=tally.__getitem__)
    g &= ~old_edges_at(n,busy)
    graphs.append(g)
    reports.append(expected_word(n,g)[0])
    for i in range(p):
        if i in fixed and fixed[i] != busy:
            continue
        w = reports[-1]
        e = next(spent_edge(n,i,v) for v in range(4) if v != busy
                 and not legal(n,g & ~(1 << spent_edge(n,i,v)),w))
        assert g >> e & 1
        g ^= 1 << e
        graphs.append(g)
        reports.append(expected_word(n,g)[0])
        assert reports[-1] and reports[-1] != w
    runs = 1 + sum(u!=v for u,v in zip(reports,reports[1:]))
    assert runs >= n-1+(n-3+3)//4 and all(legal(n,y,w) for y,w in zip(graphs,reports))
    assert all(not b & ~a for a,b in zip(graphs,graphs[1:]))
    if emit:
        prog = two_deficit_cut(n,tuple((i,i) for i in range(p)))
        vals = prog.circuit.evaluate([sum((y >> e & 1) << j for j,y in enumerate(graphs)) for e in prog.cells],
                                     (1 << len(graphs))-1)
        assert reports == [read([u[0] for u in prog.vertices],vals,j) for j in range(len(graphs))]
    print('Terminal-reset chain, spent endpoints, actual named runs, emitted-array replay',
          n,sorted(tally.items()),runs,emit,flush=True)


def parallel_bucket_move(n, pair, omit, row, col, chose_left):
    # Under omission of the opposite terminal the newly deleted edge either uses
    # that absent terminal or duplicates an existing obstruction to this orientation.
    if omit == row:
        v = col if chose_left else 1-row
    else:
        v = 5-col if chose_left else row
    return spent_edge(n,pair,v)


def paired_bucket_gates():
    n, pair = 3, 0
    p = n-2
    terminals = [p,p+1,n+p,n+p+1]
    full = ((1 << (n*n))-1)^1
    tests = 0
    for row,col in product(range(2),range(2,4)):
        old_edge = n*(p+row)+p+col-2
        for omit in (row,col):
            y = full ^ (1 << old_edge) ^ (1 << spent_edge(n,pair,omit))
            for left in (False,True):
                taken = [h for i,h in enumerate(terminals) if i != omit] + [pair if left else n+pair]
                w = sum(1 << h for h in taken)
                assert legal(n,y,w)
                e = parallel_bucket_move(n,pair,omit,row,col,left)
                z = y & ~(1 << e)
                assert y != z and not legal(n,z,w)
                for other in (row,col):
                    chosen = sum(1 << h for i,h in enumerate(terminals) if i != other)
                    assert any(legal(n,z,chosen|bit) for bit in (1<<pair,1<<(n+pair)))
                tests += 1
    print('Individual raw repairs retaining both choices of old omission', tests,flush=True)


def two_bucket_chain(n, emit):
    p = n-2
    full = ((1 << (n*n))-1)^sum(1 << (n*i+i) for i in range(p))
    fixed, tally = {}, Counter()
    graphs = [full]
    reports = [expected_word(n,full)[0]]
    def advance(y):
        assert not y & ~graphs[-1] and y != graphs[-1]
        graphs.append(y)
        w = expected_word(n,y)[0]
        assert legal(n,y,w)
        reports.append(w)
    for _ in range(p-1):
        y,w = graphs[-1],reports[-1]
        trials = [(tally[v],v,i) for i in range(p) if i not in fixed for v in range(4)
                  if not legal(n,y & ~(1 << spent_edge(n,i,v)),w)]
        _,v,i = min(trials)
        fixed[i] = v
        tally[v] += 1
        advance(y ^ (1 << spent_edge(n,i,v)))
        assert reports[-1] != w
    y,w = graphs[-1],reports[-1]
    terminals = [p,p+1,n+p,n+p+1]
    def score(row,col):
        hit = bool(w >> terminals[row] & w >> terminals[col] & 1)
        return tally[row]+tally[col]+hit
    row,col = max(product(range(2),range(2,4)),key=lambda pair:score(*pair))
    assert 2*score(row,col) >= p
    e = n*terminals[row]+terminals[col]-n
    advance(y ^ (1 << e))
    spent = set()
    old_pinned = False
    while True:
        y,w = graphs[-1],reports[-1]
        omit, = [v for v in (row,col) if not w >> terminals[v] & 1]
        available = [i for i,v in fixed.items() if v == omit and i not in spent]
        if available:
            i = available[0]
            spent.add(i)
            e = parallel_bucket_move(n,i,omit,row,col,bool(w >> i & 1))
            advance(y & ~(1 << e))
            assert reports[-1] != w
        elif not old_pinned:
            pin = col if omit == row else row
            advance(y & ~old_edges_at(n,pin))
            old_pinned = True
            assert reports[-1] != w
        else:
            break
    assert len(spent) == tally[row]+tally[col]
    i, = set(range(p))-set(fixed)
    y,w = graphs[-1],reports[-1]
    e = next(spent_edge(n,i,v) for v in range(4) if not legal(n,y & ~(1 << spent_edge(n,i,v)),w))
    advance(y ^ (1 << e))
    assert reports[-1] != w
    runs = 1+sum(u!=v for u,v in zip(reports,reports[1:]))
    lower = n+(n-1)//2
    assert runs >= lower and lower == (3*n+1)//2-1
    if emit:
        prog = two_deficit_cut(n,tuple((i,i) for i in range(p)))
        vals = prog.circuit.evaluate([sum((y >> e & 1) << j for j,y in enumerate(graphs)) for e in prog.cells],
                                     (1 << len(graphs))-1)
        assert reports == [read([u[0] for u in prog.vertices],vals,j) for j in range(len(graphs))]
    print('Two live omissions: side, guaranteed/observed runs, released units, emitted-array replay',
          n,lower,runs,len(spent),emit,flush=True)


def physical():
    n = 4
    cases = [0xffff ^ 1 ^ (1<<5)]
    cases += [cases[0] ^ (1<<15),cases[0] ^ (1<<15) ^ (1<<10),0x1111 & ~(1|(1<<5))]
    cases.append(bottleneck(4))
    for isolates in (1,2):
        p = two_deficit_cut(4,((0,0),(1,1)))
        host = PermissionHost(8+isolates,5)
        core_entries = len(p.circuit.ops)
        wires = zero_gated_native(p,host)
        assert len(p.circuit.inversions) == 3
        vals = p.circuit.evaluate([sum((y >> e & 1) << j for j,y in enumerate(cases)) for e in p.cells],
                                  (1 << len(cases))-1)
        checked = []
        for t,y in enumerate(cases):
            w,d = expected_word(n,y)
            raw = bytearray(vals[wire] >> t & 1 for wire in wires)
            if not d:
                assert not any(raw)
                continue
            assert raw == host.lift({1+i for i in range(8) if w >> i & 1}) + bytearray(3*len(host.permissions))
            permission = [int(j<8 and (i//n == j//n or y >> (i*n+j-n) & 1))
                          for i,j in combinations(range(8+isolates),2)]
            suffix = list(host.printed_permissions(permission))
            for block in (host.clauses,suffix):
                assert all(any(raw[abs(lit)] == (lit>0) for lit in row) for row in block)
            checked.append((y,d,w,len(host.clauses)+len(suffix)))
        print('Physical vertex count, graph/complete entries, original checked positive words',
              8+isolates,core_entries,len(p.circuit.ops),checked,flush=True)


if __name__ == '__main__':
    for n in (2,3,4):
        all_inputs(n,tuple((i,i) for i in range(n-2)),(n-2,n-2))
    side_three_exact()
    print('Disjoint old punctures of price six',old_prices(),flush=True)
    for k in (2,4):
        padded_options(k)
    growing(8)
    growing(16)
    for n in (4,5):
        all_switches(n)
    for n in (8,15,28):
        revisit_chain(n, n != 28)
    paired_bucket_gates()
    for n in (7,12,23):
        two_bucket_chain(n,n!=23)
    physical()
