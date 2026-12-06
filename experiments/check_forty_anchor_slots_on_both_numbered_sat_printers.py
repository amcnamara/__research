"""Observe actual forty-index anchors and fresh pair laws on native files exhausting sixty indices."""

from collections import Counter,defaultdict
from fractions import Fraction
from itertools import combinations
from pathlib import Path
from random import Random
from tempfile import TemporaryDirectory

from charged_quartet_cuts_on_expanding_sat_sources import signed_bank_weights
from check_hidden_index_alphabets_on_identical_numbered_sat_clauses import rescore
from check_packed_numbered_words_on_physical_sat_conflicts import write_native
from check_punctured_endpoint_counts_on_signed_sat_prints import two_domain_graph
from high_girth_tables_for_balanced_pivot_sources import ordinary_rows
from identifying_left_queries_from_opposite_folded_banks import consistent
from observing_signed_sat_banks_on_disjoint_index_pairs import indexed_bank_views,index_panels
from packed_numbered_words_on_physical_sat_conflicts import PackedNative
from reading_folded_sat_domains_after_support_erasing_trims import match_signed_links
from removing_copy_indices_from_complete_signed_stars import remove_indices


def packet():
    exposure,_,_ = two_domain_graph(with_matching_probes=True,with_index_chart=True)
    arms = exposure[1][0]
    first,second = next((e,f) for e in sorted(arms[0]) for f in sorted(arms[1])
                        if len(set(e[:2]) & set(f[:2]))==1)
    old = (first,second)
    bases = sorted(set(first[:2]+second[:2]))
    rng = Random(59831)
    names = iter(rng.sample(range(1,18001),180))
    physical = {(x,i):next(names) for x in bases for i in range(60)}
    order = sorted(range(60),key=lambda i:min(physical[x,i] for x in bases))
    physical = {(x,j):physical[x,i] for j,i in enumerate(order) for x in bases}
    held = {v:(x,i,rng.randrange(2)) for (x,i),v in physical.items()}
    panels = list(index_panels(range(60),5))
    frames = []
    def record(layout,reverse,phases):
        bank = [[],[]]
        for side in (0,1):
            x,y,h = old[side^reverse]
            for (i,j),f in zip(layout[side],phases[side],strict=True):
                a = physical[x,j if f else i]
                b = physical[y,i if f else j]
                hraw = h ^ held[a][2] ^ held[b][2]
                g = rng.randrange(2)
                bank[side].extend((-a if g else a,-b if hraw^g else b))
        frame = tuple(bank[0]+bank[1])
        assert {held[abs(v)][1] for v in frame} == set(range(60))
        frames.extend((frame,tuple(-v for v in frame)))

    def receives(layout,slots):
        return any(all(set(slots[b]) <= set(layout[b^s]) for b in (0,1)) for s in (0,1))

    for panel,(slots,fresh) in enumerate(panels):
        used = set(v for arm in slots for p in arm for v in p)
        for pair in fresh:
            for dest in (0,1):
                remaining = sorted(set(range(60))-used-set(pair))
                rng.shuffle(remaining)
                fill = [tuple(sorted(e)) for e in zip(remaining[::2],remaining[1::2],strict=True)]
                A = [[],[]]
                A[dest] = [pair]+fill[:4]
                A[1^dest] = fill[4:]
                layout = tuple(slots[b]+tuple(A[b]) for b in (0,1))
                assert [i for i,(s,_) in enumerate(panels) if receives(layout,s)] == [panel]
                for rev in (0,1):
                    for flip in (0,1):
                        record(layout,rev,[(0,)*10+(flip,)*5]*2)
    # These unbiased calibration layouts expose all legal cooccurrences inside the same
    # right scope. None is a complete 40-index registered event in either orientation.
    graph = {v:set() for v in held}
    for trial in range(2000):
        perm = list(range(60))
        rng.shuffle(perm)
        pairs = [tuple(sorted(p)) for p in zip(perm[::2],perm[1::2],strict=True)]
        layout = (pairs[:15],pairs[15:])
        if any(receives(layout,s) for s,_ in panels):
            continue
        record(layout,rng.randrange(2),[[rng.randrange(2) for _ in range(15)] for _ in range(2)])
        sites = set(map(abs,frames[-1]))
        for v in sites:
            graph[v].update(sites-{v})
        if all(len(partners) == 3*59 for partners in graph.values()):
            break
    else:
        raise AssertionError("the calibrated sixty-color contact graph is incomplete")
    return frames,held,old


def measure(path):
    native = PackedNative(path)
    weights = signed_bank_weights(native.raw.rows)
    def keep_names(core,scopes,index):
        return {v:v for v in index}
    received = remove_indices(weights,omit_connectors=False,match_names=keep_names)
    views = indexed_bank_views(received.weights,received.index,5,Fraction(1,100))
    # Reference masks, bank identities and signs are absent. Either measured orientation
    # supplies an honest active edge family for a gauge-correct exterior.
    key = min(views.extended,key=lambda p:tuple(tuple(sorted(a)) for a in p))
    edges = views.extended[key][0]
    exterior = consistent(edges,sorted(received.index))
    if exterior is None:
        raise ValueError("a signed law has no consistent active word")
    words = tuple(native.word(exterior,f) for f in (0,1))
    return native,received,views,words


def check():
    frames,held,old = packet()
    raw = ordinary_rows(tuple(enumerate(frames)))
    with TemporaryDirectory(prefix='sat-40-registers-') as root:
        for decor in (False,True):
            path = Path(root)/'registered.i32'
            digest = write_native(path,raw,decor)
            expected = ('0d3643884d11e083079cb9d10c21ed5fd8789e38dc540bca1bd43ac4c8e6cf17',
                        'dd263708acdeaafb700c0433fefee5ac65a1b7e5e3056ef3f63ec3323efa1022')
            assert digest == expected[int(decor)]
            native,indexed,views,words = measure(path)
            assert set(indexed.index) == set(held) and all(i==held[v][1] for v,i in indexed.index.items())
            assert len(views.laws) == views.child_means == views.pure_parents == 2 and views.panels == 4
            requested = {(0,t) for t in range(1,60)} | {(1,2)}
            for small,big in views.extended.items():
                found = []
                for side,arm in enumerate(big):
                    back = set()
                    for a,b,h in arm:
                        x,i,g = held[a]
                        y,j,t = held[b]
                        back.add((*sorted((x,y)),h^g^t))
                    assert len(back) == 1 and len(arm) == 120
                    assert {tuple(sorted((indexed.index[a],indexed.index[b]))) for a,b,_ in arm} == requested
                    assert sorted(views.laws[small][side].values()) == [Fraction(1,6)]*6
                    found.append(back.pop())
                assert tuple(found) in (old,old[::-1])
            try:
                remove_indices(signed_bank_weights(native.raw.rows),omit_connectors=False,match_names=match_signed_links)
            except ValueError as err:
                assert 'no shared signed context' in str(err)
            else:
                raise AssertionError("the earlier method manufactured a 59-slot comparison at I=60")
            for word,cost in words:
                n,actual = rescore(path,word)
                assert actual == cost == 0
            print('Sixty-index genuine file',digest,'pivots',len(frames),'clauses',n,
                  'unsigned index assignments',len(indexed.index),'panels/means',
                  views.panels,views.child_means,'all 120 ordered target placements per arm,',
                  'prior 59-slot context absent; physical words 0/0.',flush=True)


if __name__ == '__main__':
    check()
