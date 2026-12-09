"""Check every pair of guesses at side three and score the merged raw words."""

from collections import Counter
from itertools import combinations
from random import Random

from check_named_hall_cliques_on_positive_cross_permissions import read
from check_named_hall_cuts_with_one_unmatched_pair import full_matchings, legal
from check_shared_negations_on_matching_products import pack
from clique_permissions_on_a_three_occurrence_cover import PermissionHost
from hall_words_from_a_public_library_of_matching_guesses import first_covering_cut, library_cut
from naming_hall_cuts_with_one_unmatched_pair import installed_cut, unnamed_cut, zero_gated_native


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


def native(library, positives, bad, negative, *, priority=False):
    n = 3
    for vertices in (7,8):
        p = (first_covering_cut if priority else library_cut)(n,library)
        initial = len(p.circuit.ops)
        host = PermissionHost(vertices, n+1)
        wires = zero_gated_native(p,host)
        scores = []
        for x in positives+[negative,bad]:
            y = 511^x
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
            if x != bad or priority:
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
    native(library,positives,bad,negative)
    native(library,positives,bad,negative,priority=True)
