"""Check formal traces and independently identify the positive affine outputs."""
from collections import Counter
from functools import reduce
import json
from operator import xor
import sys

from charging_the_counter_with_a_neutral_spare import signed,screen,disjoint
from replay_a_printed_cubic_extension_trace import verify,lift_word
from checking_every_gate_on_the_exclusive_choice_pin import inverse
from checking_the_printed_losses_after_matching_graphic_choices import lift,score
from reading_two_capacity_tests_on_the_same_hidden_slots import read
from two_families_of_odd_demands_on_the_same_slots import fixture,offered


def targets(keys,L,s):
    forms = {abs(i):v^int(i<0) for i,v in zip(keys,inverse(L),strict=True)}
    def image(goal):
        return reduce(xor,(1 if not i else forms[i[0]] for i in goal),0)
    expected = {1|(((1<<(s+4))-1)<<(j*(s+4)+1)) for j in range(s+5)}
    return image,expected


def physical(pin,sign,create=fixture,s=4,shortcut=True,reader=read):
    n,F,H,C,mark,keys,L = create(3,pin,sign,s=s,neutral=True)
    status,W,log = reader(C,flow=False)
    assert status==('verified' if pin else 'empty')
    assert log[-1]==('minimum',7-2*pin)
    proof,goals,stats,detail = signed(C,check_shortcut=shortcut)
    body = json.dumps(proof,separators=(',',':'))
    del proof
    trace = json.loads(body)
    assert (goals is not None)==bool(pin)
    sizes = verify(C,trace,affine_targets=goals)
    assert len(trace['gates'])==stats['and']+stats['xor']
    if pin:
        # The target of each output is specified on old names before replay.
        # Compare with the source clause writer, then change one output.
        image,wanted = targets(keys,L,s)
        assert len(goals)==len(wanted) and set(map(image,goals))==wanted
        assert lift_word(C,W,trace) and not score(C,W)
        u = lift(keys,W)
        x = sum((((f>>1 & u).bit_count()^f)&1)<<i for i,f in enumerate(L))
        assert all((u&1)==((u>>1 & x).bit_count()%2) for u in wanted)
        assert all(not sum(not m or W[m[0]] for m in goal)%2 for goal in goals)
        assert len(set(trace['outputs']))==s+5
        wrong = trace['outputs'].copy()
        wrong[0] = wrong[1]
        try:
            verify(C,dict(trace,outputs=wrong),affine_targets=goals)
        except ValueError:
            pass
        else:
            raise AssertionError('wrong old assertion')
        assert all(() not in item or len(item)>1 for item in goals)
    else:
        assert 'outputs' not in trace
    print('formal',pin,sign,n,len(C),len(body),dict(stats),sizes,flush=True)
    return sizes


def menu_controls():
    for s in (3,4,5,6,7,8,12,16,20):
        for extra in (False,True):
            M,y,c = offered(3,extra,s,True)
            for pin in (0,1):
                fixed,sparse,neutral = screen(M,y^c*pin)
                assert len(fixed)==s and len(neutral)==s+5
                plan = disjoint(sparse,6-pin)
                assert plan and (disjoint(sparse) is None)==bool(pin)
                loads = Counter(x for T in fixed+plan for x in T)
                assert max(loads.values())==1 and not set(neutral)&set(loads)
    print('36 pool and rectangle controls',flush=True)


if __name__=='__main__':
    if len(sys.argv)==1:
        menu_controls()
    for name in sys.argv[1:] or ['0','1']:
        for pin in (1,0):
            physical(pin,int(name))
