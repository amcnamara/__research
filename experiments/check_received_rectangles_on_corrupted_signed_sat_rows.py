"""Exercise the received rectangle SAT reader against native, path and sign controls."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from math import gcd
from pathlib import Path
from random import Random
from struct import iter_unpack
from tempfile import TemporaryDirectory

import networkx as nx

from bank_conflicts_on_received_numbered_sat_stars import numbered_bank_pair
from charging_active_cycles_when_choosing_numbered_sat_banks import conditional_numbered_pair
from check_packed_numbered_words_on_physical_sat_conflicts import write_native
from choosing_pivot_polarities_before_exterior_pairs import named_two_sat
from matching_individual_pairs_on_linear_signed_sat_stars import CoupledLoss
from matching_projected_tables_on_numbered_sat_squares import matched_numbered_pair
from packed_numbered_words_on_physical_sat_conflicts import PackedNative
from periodic_words_on_a_frustrated_exterior import read_periodic_word
from global_exterior_cuts_on_balanced_pivot_rows import global_word
from recovering_sat_rows_from_pivot_pair_rectangles import (
    containing_rectangle, integrate, observations, rectangle_exterior, rectangle_numbered_file,
)

PERIOD = 128
STEP = 31


def period(seed=82931):
    rng = Random(seed)
    n = PERIOD
    while True:
        y = []
        for _ in range(n//2):
            bit = rng.randrange(2)
            y.extend((bit,1-bit))
        x = [0]*n
        u = 0
        for _ in range(n):
            v = (u+STEP)%n
            x[v] = x[u]^y[u]
            u = v
        assert all(x[i]^x[(i+STEP)%n] == y[i] for i in range(n))
        if x[0] == x[63]:
            break
    z = [rng.randrange(2) for _ in range(n)]
    data = {(p,j):(z[p] ^ y[(p+j)%n] ^ int(j<2)) for p in range(n) for j in range(30)}
    # A half-unit flow on every undamaged incidence is feasible. Integer circulation
    # rounds both pivot sub-degrees to their adjacent integers while keeping each pair balanced.
    flow = nx.DiGraph()
    fixed = {(p,j):y[(p+j)%n] ^ int(j==1) for p in range(n) for j in (0,1)}
    for e in range(n):
        flow.add_node(e,demand=14 if y[e] else -14)
    for p in range(n):
        normal = [(p+j)%n for j in range(2,30)]
        nzero = sum(y[e]==0 for e in normal)
        low = nzero//2
        flow.add_node((p,0), demand=low)
        flow.add_node((p,1), demand=nzero-14-low)
        flow.add_edge((p,0),(p,1),capacity=nzero%2)
        for e in normal:
            u,v = ((p,1),e) if y[e] else (e,(p,0))
            flow.add_edge(u,v,capacity=1)
    selected = nx.min_cost_flow(flow)
    rows = []
    for p in range(n):
        def equality(j):
            e = (p+j)%n
            if j<2:
                return fixed[p,j]
            return selected[p,1][e] if y[e] else selected[e][p,0]
        equal = [equality(j) for j in range(30)]
        neg = [int(v)^data[p,j] for j,v in enumerate(equal)]
        assert sum(neg)==15 and neg[0] == 1-z[p] and neg[1] == z[p]
        e = (p+1)%n
        # The second error has false pivot. Give it two true exterior literals at x.
        sig = {1:(1^x[e],1^x[(e+STEP)%n])}
        for bank in (0,1):
            places = [j for j in range(30) if equal[j] and neg[j]==bank]
            assert len(places) >= 6
            need_positive = len(places)//2 - int(1 in places and sig[1][0]==0)
            free_places = [j for j in places if j != 1]
            rng.shuffle(free_places)
            for i,j in enumerate(free_places):
                sig[j] = (int(i >= need_positive),)*2
        signs = []
        for j in range(30):
            if j not in sig:
                a = rng.randrange(2)
                sig[j] = a,1-a
            signs.append((neg[j],*sig[j]))
        rows.append(signs)
    return rows,x,z


def circulant(copies, naming):
    """Production only. A pair graph with odd cycles, two erroneous incidence matchings."""
    n = copies*PERIOD
    assert gcd(n,STEP)==1
    signs,x,z = period()
    rng = Random(naming)
    names = list(range(1,n+1))
    rng.shuffle(names)
    for chunk in range(copies):
        names[PERIOD*chunk+63] = names[PERIOD*chunk]
    pivots = list(range(n))
    rng.shuffle(pivots)
    rows = []
    witness = {v:x[i%PERIOD] for i,v in enumerate(names)}
    first = max(names)+1
    errors = set()
    for number,p in enumerate(pivots,first):
        witness[number] = z[p%PERIOD]
        star = []
        for j,(a,b,c) in enumerate(signs[p%PERIOD]):
            e = (p+j)%n
            u, v = names[e],names[(e+STEP)%n]
            if j < 2:
                errors.add((number,tuple(sorted((u,v)))))
            if rng.randrange(2):
                u,v,b,c = v,u,c,b
            star.append((-number if a else number,-u if b else u,-v if c else v))
        rng.shuffle(star)
        rows.extend(star)
    return rows,witness,errors


def original_costs(rows,exterior):
    costs = []
    for flip in (0,1):
        counts = defaultdict(lambda:[0,0])
        for p,a,b in rows:
            if (exterior[abs(a)]^flip)==(a<0) and (exterior[abs(b)]^flip)==(b<0):
                counts[abs(p)][p<0] += 1
        costs.append(sum(min(x) for x in counts.values()))
    return tuple(costs)


def all_paths(by_pivot, by_pair, labels):
    corrected = {}
    rejected = 0
    total = []
    for (p,e), observed in labels.items():
        ones = n = 0
        for g in by_pivot[p]-{e}:
            for v in (by_pair[e] & by_pair[g])-{p}:
                ones += labels[p,g] ^ labels[v,g] ^ labels[v,e]
                n += 1
        total.append(n)
        rejected += int(n == 2*ones)
        corrected[p,e] = observed if 2*ones == n else int(2*ones>n)
    return corrected,rejected,(min(total),max(total))


def source_checks():
    for copies in (1,2,5):
        rows,witness,errors = circulant(copies,709)
        p,e,h = observations(rows)
        true = {(p,(u,v)):witness[p]^witness[u]^witness[v] for p,(u,v) in h}
        assert {key for key in h if h[key] != true[key]}==errors
        assert len(errors)==2*len(p)
        assert all(any(witness[abs(v)]==(v>0) for v in row) for row in rows)
        assert original_costs(rows,witness)[0]==0 and max(original_costs(rows,witness))<=len(p)
        assert min(original_costs(rows,dict.fromkeys(witness,0)))>=3*len(p)
        unions = nx.Graph()
        unions.add_edges_from(e)
        assert nx.is_connected(unions) and not nx.is_bipartite(unions)
        assert len(set(map(frozenset,p.values())))==len(p)
        assert all(sum(1 if (a<0)!=(b<0) else -1 for _,a,b in matches)==0
                   for matches in group_rows(rows).values())
        try:
            integrate(h)
        except ValueError:
            pass
        else:
            raise AssertionError("full raw odd system unexpectedly solved")
        limited = rectangle_exterior(rows,12)
        assert limited.changed_rows==2*len(p) and sorted(original_costs(rows,limited.exterior))==sorted(original_costs(rows,witness))
        if copies==1:
            unconstrained,ties,counts = all_paths(p,e,h)
            assert not ties and unconstrained==true
            print('Complete unrejected paths per edge',counts,flush=True)
        print('Received raw period lift',copies,'pivots',len(p),'wrong odd rows',len(errors),
              'used rectangles',limited.rectangles,'least vote margin',limited.least_vote_margin,
              'constant',original_costs(rows,dict.fromkeys(witness,0)),flush=True)


def group_rows(rows):
    groups=defaultdict(list)
    for row in rows:
        groups[tuple(sorted(map(abs,row[1:])))].append(row)
    return groups


def full_scores(printed, answer):
    measured = tuple(sum(not any(word[abs(v)]==(v>0) for v in row) for row in printed)
                     for word in answer.words)
    assert measured == tuple(answer.costs)
    return measured


def native(folder, naming, decorated):
    rows, _, _ = circulant(1,naming)
    path = folder / f'rectangle-{naming}-{int(decorated)}.rows'
    receipt = write_native(path,rows,decorated)
    result, words = rectangle_numbered_file(path,12)
    wire = PackedNative(path)
    printed = tuple(iter_unpack('<iii',wire.rows))
    raw = wire.raw.rows
    groups = {s.pivot:raw[30*i:30*(i+1)] for i,s in enumerate(wire.raw.stars)}
    names = {abs(x) for _,a,b in raw for x in (a,b)}
    def score(bits):
        return tuple(word.score(wire.rows) for word,_ in (wire.word(bits,i) for i in (0,1)))
    values = {'rectangle':tuple(word.score(wire.rows) for word,_ in words)}
    assert min(values['rectangle'])==0 and max(values['rectangle'])<=128
    print('Native file',path.name,receipt,len(printed),values,flush=True)
    for method,reader in (('full signed fork',lambda p:matched_numbered_pair(p,4)),
                          ('conflict bank',numbered_bank_pair),('active cycles',conditional_numbered_pair)):
        old = reader(printed)
        values[method] = full_scores(printed,old)
        print('Native',method,getattr(old,'method',None),values[method],flush=True)
    banks = [[[ (a,b) for p,a,b in star if (p<0)==negative] for negative in (False,True)]
             for star in groups.values()]
    for backwards in (False,True):
        law = CoupledLoss(banks,names,{})
        if backwards:
            law.roots.reverse()
        bits,_,_,_ = law.fill(False)
        values['reverse product' if backwards else 'forward product'] = score(bits)
    for flip in (False,True):
        constrained = tuple((a,b) for p,a,b in raw if (p<0)==flip)
        assert named_two_sat(names,constrained) is None
    cut = global_word(raw,set(groups))
    values['signed all-edge cut'] = score({v:cut.word[v] for v in names})
    bp,be,h = observations(raw)
    all_votes,_,_ = all_paths(bp,be,h)
    values['unrestricted three-edge votes'] = score(integrate(all_votes))
    print('Native product orders, cuts and paths',values,flush=True)
    periodic = read_periodic_word(raw)
    values['period sixty'] = score({v:periodic.word[v] for v in names})
    print('Native period sixty',periodic.method,periodic.failures,values['period sixty'],flush=True)
    return receipt,values


if __name__ == '__main__':
    source_checks()
    with TemporaryDirectory() as tmp:
        for naming in (709,893):
            bare,first = native(Path(tmp),naming,False)
            decorated,second = native(Path(tmp),naming,True)
            assert first==second and bare!=decorated
