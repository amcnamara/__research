"""Check every pair of guesses at side three and score the merged raw words."""

from collections import Counter
from itertools import combinations
from random import Random

from check_named_hall_cliques_on_positive_cross_permissions import catalogue, read
from check_named_hall_cuts_with_one_unmatched_pair import full_matchings, legal, word
from check_shared_negations_on_matching_products import pack
from clique_permissions_on_a_three_occurrence_cover import PermissionHost
from fair_coin_circuits_for_named_matching_witnesses import compile_by_rank
from graphic_nullity_gates_for_bipartite_matching_witnesses import GateList
from hall_words_from_a_public_library_of_matching_guesses import first_covering_cut, library_cut
from naming_hall_cuts_with_one_unmatched_pair import CutProgram, installed_cut, unnamed_cut, zero_gated_native


def edges(n, mask):
    return tuple(divmod(e, n) for e in range(n*n) if mask >> e & 1)


def independent_rows(n, missing, full, near):
    # Exhaust every permutation and every (n−1)-edge matching. A maximum can
    # expose a row iff some near matching avoiding precisely it is contained.
    if any(p & ~missing == 0 for p in full):
        return (1 << n)-1, False
    rows = 0
    for m, free in near:
        if m & ~missing == 0:
            rows |= 1 << free
    return rows, True


def outside_columns(n, missing, rows):
    neighbors = 0
    for i in range(n):
        if rows >> i & 1:
            neighbors |= (missing >> (n*i)) & ((1 << n)-1)
    return ((1 << n)-1)^neighbors


def census(n):
    top = (1 << (n*n))-1
    full = full_matchings(n)
    near = sorted({(p^(1 << e),e//n) for p in full for e in range(n*n) if p >> e & 1})
    truth = [independent_rows(n,x,full,near) for x in range(top+1)]
    keys = list(range(top+1))
    positive = pack([top^x for x in keys],n*n)
    universe = (1 << len(keys))-1
    counts, boundary = Counter(), Counter()
    case = None
    for (g,_),(h,_) in combinations(near,2):
        p = library_cut(n,(edges(n,g),edges(n,h)))
        assert len(p.circuit.inversions) == (n-1).bit_length()
        assert all(v > p.decision for v in p.circuit.inversions)
        fallback = first_covering_cut(n,(edges(n,g),edges(n,h)))
        other = fallback.circuit.evaluate(positive,universe)
        assert len(fallback.circuit.inversions) == (2*n-1).bit_length()
        values = p.circuit.evaluate(positive,universe)
        for x in keys:
            lefts = [truth[x|guess] for guess in (g,h)]
            a = lefts[0][0] & lefts[1][0]
            signal = any(yes for _,yes in lefts)
            assert bool(values[p.decision] >> x & 1) == signal
            fw = read([z[0] for z in fallback.vertices],other,x)
            fopp = read([z[1] for z in fallback.vertices],other,x)
            assert legal(n,top^x,fw) if signal else fw == 0
            assert fopp == (((1 << (2*n))-1)^fw if signal else 0)
            w = read([v[0] for v in p.vertices],values,x)
            opp = read([v[1] for v in p.vertices],values,x)
            if not signal:
                assert w == opp == 0
                counts['uncovered' if truth[x][1] else 'perfect'] += 1
            elif truth[x][0] == 0:
                boundary['valid' if legal(n,top^x,w) else 'invalid'] += 1
                if case is None and not legal(n,top^x,w):
                    case=(x,g,h,lefts,w,opp)
            else:
                b = outside_columns(n,x,a)
                assert a and w == a|(b << n) and legal(n,top^x,w)
                assert opp == ((1 << (2*n))-1)^w
                counts['covered'] += 1
                counts['both informative and distinct'] += int(
                    all(yes for _,yes in lefts) and lefts[0][0] != lefts[1][0])
                counts['neither installed'] += int(bool(g & ~x) and bool(h & ~x))
    print('Unordered different guesses and all raw graphs',n,dict(counts),dict(boundary),case,flush=True)
    return counts


def raw_cases():
    n, g, h = 3,66,136
    top = 511
    library = (edges(n,g),edges(n,h))
    p = library_cut(n,library)
    first, second = (installed_cut(n, guess) for guess in library)
    blind = unnamed_cut(n)
    programs = (first, second, p, blind)
    all_masks = list(range(512))
    reports = []
    for x in all_masks:
        y = top^x
        ws = []
        for obj in programs:
            values = obj.circuit.evaluate([y >> e & 1 for e in obj.cells],1)
            ws.append(read([w[0] for w in obj.vertices],values,0))
        reports.append(tuple(ws))
    # Saturations expose rows 6 and 5. On X=10 their intersection is row 2.
    assert reports[10] == (54,45,60,60), reports[10]
    full = full_matchings(n)
    near = {p^(1 << e) for p in full for e in range(n*n) if p >> e & 1}
    witnesses = []
    for where in (0,1):
        x = next(x for x in all_masks if reports[x][where] and not reports[x][1-where]
                 and any(m & ~x == 0 for m in near))
        witnesses.append(x)
    fail = 9
    assert fail.bit_count() == 2 and not any(m & ~fail == 0 for m in near)
    assert reports[fail][0] and reports[fail][1] and reports[fail][2] == 50
    assert not legal(n,top^fail,reports[fail][2])
    neg = full[0]
    print('Two guesses, inputs, separate/merged/full hidden reports and exact entry costs',
          (g,h),[(x,reports[x]) for x in [10,*witnesses,fail,neg]],
          [(len(s.circuit.ops),len(s.circuit.inversions)) for s in programs],flush=True)
    return library, [10,*witnesses], fail, neg


def finite_library_cut(n, guesses):
    if n != 3 or set(guesses) != {edges(3,66),edges(3,136)}:
        raise ValueError('this verified priority is for the specified side-three library')
    names = sorted({word(n,guess,orient) for guess in guesses for orient in range(4)})
    assert names == [39,43,45,51,54,57,58]
    supports = {w:r for r,w in catalogue(n)}
    ranks, labels = [], []
    for y in range(512):
        chosen = next((w for w in names if not supports[w] & ~y),0)
        label = chosen | ((63^chosen)<<6) if chosen else 0
        covers = [y^(1<<e) for e in range(9) if y>>e&1 and labels[y^(1<<e)]]
        runs = max([bool(chosen)]+[ranks[u]+(labels[u]!=label) for u in covers])
        ranks.append(int(runs))
        labels.append(label)
    assert max(ranks) == 4
    old, outputs, levels, comps = compile_by_rank(9,12,[max(0,r-1) for r in ranks],labels)
    assert levels == 4 and comps == 2304
    c = GateList(9)
    wires = list(range(9))
    for table,parents in old.gates:
        wires.append(c.gate(table,tuple(wires[k] for k in parents)))
    signed = tuple((wires[outputs[i]],wires[outputs[6+i]]) for i in range(6))
    signal = c.fold(14,(v[0] for v in signed),0)
    values = c.evaluate(pack(range(512),9),(1<<512)-1)
    assert labels == [read([wires[k] for k in outputs],values,y) for y in range(512)]
    assert len(c.inversions) == 2
    return CutProgram(c,tuple(range(9)),signal,signed)


def diagonal_guesses(n):
    pad = tuple((i,i) for i in range(n-2))
    return [pad+((i,i),) for i in range(n-2,n)]


def protected_face():
    n=4
    library=diagonal_guesses(n)
    gs=[sum(1<<(n*i+j) for i,j in guess) for guess in library]
    fixed=gs[0]&gs[1]
    top=65535^fixed
    prices=[0]*65536
    local=[(r,w,any(not r&g for g in gs)) for r,w in catalogue(n)]
    stats=Counter()
    for y in range(65536):
        if y & fixed:
            continue
        menu=[(r,w,in_library) for r,w,in_library in local if not r&~y]
        if not menu or not any(yes for _,_,yes in menu):
            continue
        # The selector is allowed ANY original legal word. Only its next input
        # must have at least one informative library member.
        prices[y]=1+min(max(prices[y^(1<<e)] for e in range(16) if r>>e&1)
                        for r,_,_ in menu)
        stats['covered']+=1
        stats['legal original reports']+=len(menu)
        stats['reports outside the two guessed families']+=sum(not yes for _,_,yes in menu)
    assert prices[top]>=5
    print('Two fixed diagonal guesses, covered four-side face and unrestricted local replies',
          gs,dict(stats),prices[top],flush=True)
    for n in (4,8,16):
        guesses=diagonal_guesses(n)
        programs=[build(n,guesses) for build in (library_cut,first_covering_cut)]
        paid=[len(p.circuit.inversions) for p in programs]
        assert paid==[(n-1).bit_length(),(2*n-1).bit_length()]
        full=(1<<(n*n))-1
        f=sum(1<<(n*i+i) for i in range(n-2))
        a,b=(1<<(n*i+i) for i in range(n-2,n))
        raw=[full^(f|extra) for extra in (0,a,b,a|b)]
        for k,p in enumerate(programs):
            val=p.circuit.evaluate(pack(raw,n*n),15)
            ws=[read([w[0] for w in p.vertices],val,j) for j in range(4)]
            assert all(legal(n,raw[j],ws[j]) for j in (1,2)) and ws[3]==0
            assert legal(n,raw[0],ws[0]) == bool(k)
        print('Same library on both rank promises, gate entries and paid NOTs',n,
              [(len(p.circuit.ops),len(p.circuit.inversions)) for p in programs],flush=True)
    return library


def native(n, library, positives, bad, negative, build):
    for vertices in (2*n+1,2*n+2):
        p = build(n,library)
        initial = len(p.circuit.ops)
        host = PermissionHost(vertices, n+1)
        wires = zero_gated_native(p,host)
        scores = []
        for x in positives+[negative,bad]:
            y = ((1 << (n*n))-1)^x
            values = p.circuit.evaluate([y >> e & 1 for e in p.cells],1)
            w = read([pair[0] for pair in p.vertices],values,0)
            raw = bytearray(values[wire] for wire in wires)
            if x == negative:
                assert not any(raw)
                continue
            enabled = [int(j < 2*n and (i//n == j//n or (y >> (n*i+j-n)) & 1))
                       for i,j in combinations(range(vertices),2)]
            switch = list(host.printed_permissions(enabled))
            failures = sum(not any(raw[abs(l)]==(l>0) for l in row)
                           for block in (host.clauses,switch) for row in block)
            if x != bad or build != library_cut:
                assert not failures and legal(n,y,w)
                chosen = {i+1 for i in range(2*n) if w >> i & 1}
                assert raw == host.lift(chosen)+bytearray(3*len(host.permissions))
            else:
                assert failures
            scores.append((x,w,failures,len(host.clauses)+len(switch)))
        print('Original signed host, paid/complete entries, NOTs, literal failures',vertices,initial,
              len(p.circuit.ops),len(p.circuit.inversions),scores,flush=True)


def growing(n, size):
    rng = Random(301+n)
    library = []
    for free in range(size):
        cols = list(range(n))
        rng.shuffle(cols)
        library.append(tuple(zip((i for i in range(n) if i != free%n),cols)))
    p = library_cut(n,library)
    assert len(p.circuit.inversions) == (n-1).bit_length()
    gs = []
    for guess in library:
        x = sum(1 << (i*n+j) for i,j in guess)
        gs.append(x)
        row, = set(range(n))-{i for i,_ in guess}
        col, = set(range(n))-{j for _,j in guess}
        gs.append(x|(1 << (n*row+col)))
    top = (1 << (n*n))-1
    values=p.circuit.evaluate(pack([top^x for x in gs],n*n),(1 << len(gs))-1)
    for j,x in enumerate(gs):
        word = read([w[0] for w in p.vertices],values,j)
        assert word == 0 if j%2 else legal(n,top^x,word)
    if n <= 7:
        independent = unnamed_cut(n)
        prior = independent.circuit.evaluate(pack([top^x for x in gs],n*n),(1 << len(gs))-1)
        assert all((read([w[0] for w in independent.vertices],prior,j) == 0 if j%2 else
                    legal(n,top^x,read([w[0] for w in independent.vertices],prior,j)))
                   for j,x in enumerate(gs))
        print('Same growing inputs, factorial positive exposure entries/NOTs', n,
              len(independent.circuit.ops),len(independent.circuit.inversions),flush=True)
    print('Growing independent inputs: side, guesses, entries, NOTs, named controls',
          n,size,len(p.circuit.ops),len(p.circuit.inversions),len(gs),flush=True)


if __name__ == '__main__':
    census(2)
    counts=census(3)
    assert counts['covered'] == 24039
    library,positives,bad,negative=raw_cases()
    growing(7,7)
    growing(12,8)
    for build in (library_cut,first_covering_cut,finite_library_cut):
        native(3,library,positives,bad,negative,build)
    diagonal=protected_face()
    fixed=33
    for build in (library_cut,first_covering_cut):
        native(4,diagonal,[fixed|1024,fixed|32768],fixed,fixed|1024|32768,build)
