"""Replay the proof without graphic data. CMR_GRAPHIC selects the external recognizer."""
from collections import Counter
from itertools import combinations, product
import json

from compiling_a_tutte_barrier_from_signed_graphic_menus import compile_tutte, barrier
from compiling_a_hall_refutation_from_public_signed_choices import compile_hall
from nonrooted_choices_on_faces_and_cubic_graphs import printed, hubs, cubic
from matching_nonrooted_menus_by_their_graphic_differences import read
from replay_a_printed_cubic_extension_trace import verify, lift_word


def small():
    # Direct assignments include unused labels. Test each selected odd component
    # on every local label and allow several symbols at an adjacent pair.
    hist = Counter()
    for t in range(1,5):
        for offers in product(range(1,8),repeat=t):
            T = [set(1<<i for i in range(3) if x>>i & 1) for x in offers]
            ok = {0}
            for X in T:
                ok = {z^x for z in ok for x in X}
            for y in range(8):
                cut = barrier(T,y)
                assert (cut is None)==(y in ok)
                if cut is None:
                    hist['yes']+=1
                    continue
                A,odd,colors = cut
                hist['no']+=1
                hist['empty']+=not A
                hist['large']+=any(len(c)>1 for c in odd)
                for c,Q in zip(odd,colors):
                    for i,X in enumerate(T):
                        if i not in A:
                            assert all((j in Q)==(i in c) for j in X)
                    assert (sum(bool(x&y) for x in Q)+sum(i<t for i in c))%2
    return hist


def triangles():
    # Two hubs, four triangles. Each triangle has spokes to both hubs.
    M=[[] for _ in range(14)]
    j=0
    for a,b in combinations(range(14),2):
        if (a<2<=b and a==(b-2)%3%2) or (2<=a and (a-2)//3==(b-2)//3):
            M[a].append(1<<j)
            M[b].append(1<<j)
            j+=1
    # Give the last two triangles one odd spoke apiece.
    return M, M[8][0]^M[11][0]


def merged():
    M,y=hubs(5,True)
    # Both new directions occur on two different menus. The final menu
    # absorbs either change, and two earlier pairs of offers coalesce.
    p,q=1<<15,1<<16
    M[0].append(M[0][0]^p)
    M[1].append(M[1][0]^q)
    M.append([0,p,q,p^q])
    return M,y


def trial(name,M,y,good,sign,expected):
    C=printed(M,y,sign)[3][0]
    assert read(C,True)[0]=="empty"
    assert compile_hall(C) is None
    payload,stats=compile_tutte(C,force=True)
    data=json.dumps(payload,separators=(',',':'),sort_keys=True)
    cert=json.loads(data)
    check=verify(C,cert)
    k=stats['cut'][1]
    assert k>0 and stats['depth']==check['depth']==(k-1).bit_length()
    assert stats['definitions']==check['added']
    assert (stats['periods'],len(stats['barrier']),stats['odd'])==expected
    assert stats['pairs']==k*k*(k+1)//2
    assert stats['demand'].bit_count()==y.bit_count()
    assert len({abs(a) for r in C for a in r})+len(cert['gates'])==check['variables']
    W=printed(M,good,sign)[3][0]
    label,w,_=read(W,True)
    assert label=="verified" and compile_tutte(W,force=True) is None
    assert len(W)==len(C) and lift_word(W,w,cert)
    try:
        verify(W,cert)
    except ValueError:
        pass
    else:
        raise AssertionError('a refutation survived the changed parity')
    print(name,sign,stats,check,'JSON',len(data),'word',len(w),flush=True)


if __name__=='__main__':
    print('small',small(),flush=True)
    for sign in (0,1):
        for name,case,expected in (
            ('hubs',hubs(5,True),(0,3,(1,)*5)),
            ('merged',merged(),(2,3,(1,)*5)),
            ('triangles',triangles(),(0,2,(3,)*4))):
            M,good=case
            trial(name,M,0,good,sign,expected)
        M,y=cubic(2,True)
        trial('dummies',M,y,0,sign,(0,4,(1,)*6))
