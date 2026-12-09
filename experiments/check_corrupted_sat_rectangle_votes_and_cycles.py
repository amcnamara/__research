"""Independent vote enumeration, global-cycle checks and literal words on a collision of SAT rectangles."""

from collections import deque
from itertools import combinations, permutations, product
from pathlib import Path
from random import Random
from struct import iter_unpack
from tempfile import TemporaryDirectory

import networkx as nx

from check_fair_radius_one_rules_on_registered_sat_stars import scaled_socket
from check_packed_numbered_words_on_physical_sat_conflicts import write_native
from check_received_rectangles_on_corrupted_signed_sat_rows import (
    all_paths, circulant, full_scores,
)
from matching_projected_tables_on_numbered_sat_squares import matched_numbered_pair
from packed_numbered_words_on_physical_sat_conflicts import PackedNative
from recovering_sat_rows_from_pivot_pair_rectangles import (
    integrate, observations, rectangle_numbered_file, rectangle_predictions,
)


def worst(k,t):
    n = k-1
    def capacity(a,b,d):
        return min(a*b,d*min(a,b))
    return max(n*(a+b)-2*a*b + capacity(a,b,t-1) + capacity(n-a,n-b,t)
               for a,b in product(range(min(n,t)+1),repeat=2))


def count_predictions(side,errors):
    return sum(((0,j) in errors) ^ ((i,j) in errors) ^ ((i,0) in errors)
               for i,j in product(range(1,side),repeat=2))


def all_matchings(k):
    for n in range(k+1):
        for rows in combinations(range(k),n):
            for cols in permutations(range(k),n):
                yield set(zip(rows,cols))


def finite_votes():
    matching_cases = dense_cases = 0
    for k in range(2,7):
        maximum = 0
        for errors in all_matchings(k):
            maximum = max(maximum,count_predictions(k,errors))
            matching_cases += 1
        assert maximum == worst(k,1)
    for t, k in ((2,3),(2,4),(3,3)):
        maximum = 0
        for mask in range(1 << (k*k)):
            rows = [(mask >> (k*i)) & ((1<<k)-1) for i in range(k)]
            if max(x.bit_count() for x in rows)>t or any(sum((r>>j)&1 for r in rows)>t for j in range(k)):
                continue
            errors = {(i,j) for i in range(k) for j in range(k) if (rows[i]>>j)&1}
            maximum = max(maximum,count_predictions(k,errors))
            dense_cases += 1
        assert maximum == worst(k,t)
    thresholds = [next(k for k in range(2,31) if 2*worst(k,t)<(k-1)**2) for t in (1,2,3)]
    assert thresholds==[6,12,17]
    print('Rectangular adversaries',matching_cases,'matchings and',dense_cases,
          'higher-degree masks; first sufficient sides',thresholds,flush=True)


def rows_from_labels(rosters, pairs, labels, seed):
    rng = Random(seed)
    first = 1+max(max(e) for e in pairs)
    rows = []
    for i,roster in enumerate(rosters):
        row_names = list(roster)
        rng.shuffle(row_names)
        for j,e in enumerate(row_names):
            u,v = pairs[e]
            n = int(j>=15)
            b = rng.randrange(2)
            c = 1 ^ n ^ b ^ labels[i,e]
            rows.append((-(first+i) if n else first+i,-u if b else u,-v if c else v))
    return rows


def collision(fan=91):
    # Two lists through the central pivot have a narrow common interface with a heavier third list.
    left = list(range(15))
    right = list(range(15,30))
    rosters = [left+right] + [left+list(range(30,45)) for _ in range(6)]
    rosters += [right+list(range(45,60)) for _ in range(6)]
    rosters += [[0,15]+list(range(60,88)) for _ in range(fan)]
    pairs = [(2*i+1,2*i+2) for i in range(88)]
    rng = Random(6041)
    x = {v:rng.randrange(2) for pair in pairs for v in pair}
    z = [rng.randrange(2) for _ in rosters]
    labels = {(i,e):z[i]^x[pairs[e][0]]^x[pairs[e][1]] for i,r in enumerate(rosters) for e in r}
    labels[0,15] ^= 1
    rows = rows_from_labels(rosters,pairs,labels,482)
    p0 = 1+max(x)
    return rows,(p0,pairs[0]),(p0,pairs[15])


def inconsistent_cycle():
    cycle = [(1,2),(2,3),(3,4),(1,4)]
    pairs = cycle + [(5+2*i,6+2*i) for i in range(28)]
    common = list(range(4,32))
    rosters = [[0,2]+common for _ in range(6)] + [[1,3]+common for _ in range(6)]
    labels = {(i,e):(i%2)^int(e==0) for i,r in enumerate(rosters) for e in r}
    return rows_from_labels(rosters,pairs,labels,904)


def tree_bits(adjacency, parity, start):
    bits = {start:0}
    todo = deque([start])
    while todo:
        u = todo.popleft()
        for v in sorted(adjacency[u]):
            if v not in bits:
                bits[v] = bits[u]^parity(u,v)
                todo.append(v)
    return bits


def tree_exteriors(rows):
    """BFS signed spanning tree first, then a spanning forest on the original exterior."""
    bp,be,h = observations(rows)
    graph = dict(bp)
    graph.update(be)
    bits = tree_bits(graph,lambda u,v:h[u,v] if isinstance(u,int) else h[v,u],min(bp))
    assert len(bits)==len(graph)
    outer = nx.Graph()
    outer.add_edges_from(be)
    for orientation in (0,1):
        exterior = {}
        for component in nx.connected_components(outer):
            exterior.update(tree_bits(outer,lambda u,v:bits[tuple(sorted((u,v)))]^orientation,min(component)))
        yield exterior


def other_native(folder):
    raws = {'circulant':circulant(1,709)[0],'fan collision':collision()[0],
            'inconsistent outer cycle':inconsistent_cycle(),'no alternative path':scaled_socket()}
    for kind,rows in raws.items():
        previous = None
        for decorated in (False,True):
            path = folder/f'{kind}-{int(decorated)}.rows'
            digest = write_native(path,rows,decorated)
            wire = PackedNative(path)
            raw = wire.raw.rows
            bp,be,h = observations(raw)
            def scores(bits):
                return tuple(word.score(wire.rows) for word,_ in (wire.word(bits,f) for f in (0,1)))
            if kind=='no alternative path':
                assert max(map(len,be.values()))==1
                try:
                    rectangle_numbered_file(path,6)
                except ValueError as exc:
                    assert 'lacks a covering rectangle' in str(exc)
                else:
                    raise AssertionError("unique-pair socket passed the rectangle test")
                current = 'no rectangle'
            elif kind=='inconsistent outer cycle':
                corrected,_,margin = rectangle_predictions(bp,be,h,6)
                assert corrected==h and margin==25
                try:
                    integrate(corrected)
                except ValueError as exc:
                    assert 'do not integrate' in str(exc)
                else:
                    raise AssertionError("frustrated even outer cycle accepted")
                current = ('inconsistent',min((scores(x) for x in tree_exteriors(raw)),key=lambda c:(max(c),sum(c))))
            elif kind=='circulant':
                current = ('tree',min((scores(x) for x in tree_exteriors(raw)),key=lambda c:(max(c),sum(c))))
            else:
                _,e,f = collision()
                true = h.copy()
                true[f] ^= 1
                repaired,_,margin = rectangle_predictions(bp,be,h,6)
                assert repaired==true and margin>0
                state = h
                for step in range(4):
                    state,_,_ = all_paths(bp,be,state)
                    assert {key for key in true if true[key]!=state[key]}==({e} if step%2==0 else {f})
                    try:
                        integrate(state)
                    except ValueError:
                        pass
                    else:
                        raise AssertionError("a nonzero protected square syndrome disappeared")
                full = matched_numbered_pair(iter_unpack('<iii',wire.rows),4)
                old = full_scores(tuple(iter_unpack('<iii',wire.rows)),full)
                tree = min((scores(x) for x in tree_exteriors(raw)),key=lambda c:(max(c),sum(c)))
                current = ('protected',scores(integrate(true)),'tree',tree,'old',full.method,old,'all-path period',2)
                assert max(current[1])<=1
            print('Native control',kind,len(wire.rows),digest,current,flush=True)
            assert previous is None or previous==current
            previous = current


if __name__=='__main__':
    finite_votes()
    with TemporaryDirectory() as folder:
        other_native(Path(folder))
