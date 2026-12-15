"""Two recovered signed controls and their two one-bit siblings.

Read only signed literal triples. The printed zero-state polarity is never
used by the proof producer. Every extension is evaluated on a positive word.
"""
from collections import Counter
import json
import sys
from random import Random
from itertools import product

from matching_the_affine_syndromes_of_hidden_choice_blocks import read as rooted, acquire, choices
from matching_nonrooted_menus_by_their_graphic_differences import select as graphic
from replay_a_printed_cubic_extension_trace import verify,additions,lift_word
from proving_the_slot_count_from_local_signed_indicators import derive
from finding_a_common_capacity_from_sparse_odd_probes import pack,repeat,probes
from two_families_of_odd_demands_on_the_same_slots import fixture,offered
from reading_two_capacity_tests_on_the_same_hidden_slots import read


def positive(C,word,certificate,details,ordinary):
    # The physical names and gate definitions are those in the negative trace.
    assert lift_word(C,word,certificate)
    ids,_,_,height = additions(C,certificate)
    w = [0]+[word[i] for i in ids]
    def val(i):
        return w[abs(i)] ^ (i<0)
    for op,a,b,z in certificate['gates']:
        assert len(w)==z
        w.append((val(a)^val(b)) if op=='xor' else (val(a)&val(b)))
    assert len(w)==len(height)
    def poly(p):
        return sum(all(w[u] for u in m) for m in p) % 2
    labels = details['labels']
    assert all(1==sum(w[x] for (j,v),x in labels.items() if i==j) for i in range(8))
    hits = [sum(w[labels[p]] for p in T) for T in details['tests']]
    assert sorted(hits)==[0]+[1]*8, hits
    if not ordinary:
        assert hits==[sum(map(poly,data)) for data in details['events']]
        assert all(sum(map(poly,data))==1 for data in details['places'])
        assert not any(map(poly,details['extra']))
    return hits


def physical(extra,sign):
    bad,good = (fixture(3,p,sign,extra=extra)[3] for p in (0,1))
    assert len(bad)==len(good) and sum(a!=b for a,b in zip(bad,good))==4
    for C in [bad,good]:
        n,F,*_ = acquire(C)
        M,y,_ = choices(n,F)
        assert rooted(C)[0]=='outside' and graphic(list(map(set,M)),y)[0]=='outside'
        stats={}
        assert bool(pack(M,y,stats,slow=False))==(C==bad)
        assert stats['odd']==(6 if C==bad else 5)
    verdict,w,_ = read(good,flip=True)
    assert verdict=='verified'
    assert read(bad,flip=True)[0]=='empty'
    for ordinary in [True,False]:
        detail = {}
        result,stats = derive(bad,ordinary=ordinary,details=detail)
        body = json.dumps(result,separators=(',',':'))
        trace = json.loads(body)
        del result
        check = verify(bad,trace)
        assert check['operations']<=stats['work'] and len(trace['gates'])==stats['xor']+stats.get('and',0)
        assert (check['depth']==0)==ordinary
        hits = positive(good,w,trace,detail,ordinary)
        try:
            verify(good,trace)
        except ValueError:
            pass
        else:
            raise AssertionError('false positive after restoring the live pin')
        print('extra, sign, affine only',extra,sign,ordinary,'hits',hits,
              'bytes',len(body),stats,check,flush=True)
        del trace,detail,body


def growing():
    M,d,_ = offered(4,True)
    _,sparse = probes(M,d)
    price = {}
    Random(7).shuffle(sparse)
    r,chosen = repeat(sparse,len(M),price)
    assert r>1 and len(chosen)==r*(len(M)-3)+1
    assert max(Counter(x for T in chosen for x in T).values())==r
    print('repeated sparse tests',r,len(chosen),price,flush=True)
    for t,extra in product(range(3,13),[False,True]):
        M,d,e = offered(t,extra)
        st = {}
        p = pack(M,d,st)
        assert p
        c,chosen = p
        assert max(Counter(x for T in chosen for x in T).values())<=c
        assert len(chosen)==c*len(M)+1
        assert pack(M,d^e,{},slow=False) is None
        print('menu control',t,extra,st,flush=True)


if __name__=='__main__':
    if len(sys.argv)==3:
        physical(bool(int(sys.argv[1])),int(sys.argv[2]))
    else:
        growing()
        for setting in product([False,True],range(2)):
            physical(*setting)
