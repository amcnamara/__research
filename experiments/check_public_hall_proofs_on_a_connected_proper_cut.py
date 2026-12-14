"""Emit, serialize and independently replay proofs on signed proper cuts."""
from copy import deepcopy
from hashlib import sha256
from itertools import product
import json
from random import Random

from choosing_a_parity_branch_on_mixed_pigeonhole_guards import mixed,encode,fixture
from compiling_a_hall_refutation_from_public_signed_choices import compile_hall
from matching_the_affine_syndromes_of_hidden_choice_blocks import read
from replay_a_printed_cubic_extension_trace import lift_word,verify
from testing_public_signed_triples_without_a_complete_border import prohibited


def sample(sign,lists,targets):
    F=[]
    cols={i:set() for row in lists for i in row}
    n=0
    for choices in lists:
        bits=[]
        for i in choices:
            bits.append(1<<n)
            cols[i].add(1<<n)
            n+=1
        F.extend({a|b for b in bits[t+1:]} for t,a in enumerate(bits[:-1]))
    F.extend(c|({0} if i in targets else set()) for i,c in cols.items())
    return encode(n,mixed(n,F,37),sign,14)[0]


def connected(sign,yes,flip=False):
    # A shared optional label joins the five menus.
    M=[(0,1,2,4),(0,1,3,4),(0,2,3,4),(4,5),(4,5)]
    rows=sample(sign,M,range(3 if yes else 4))
    if flip:
        rng=Random(256)
        t=max(abs(x) for row in rows for x in row)
        # Another seven-corner pad with one old pad shared, then two
        # degrees of freedom on a pure auxiliary XOR and one duplicate row.
        from local_prime_equations_for_a_first_public_prism_pair import pins
        a,b=min(pins(rows).items())
        rows.extend(prohibited([a if not b else -a,t+1,t+2],any))
        rows.extend(prohibited([t+3,t+4,t+5],lambda bits:sum(bits)%2))
        rows.append(rows[0])
        names=list(range(1,t+6))
        rng.shuffle(names)
        chart={i:(1 if rng.getrandbits(1) else -1)*((1<<128)+11*x)
               for i,x in enumerate(names,1)}
        rows=[tuple(rng.sample([chart[abs(i)]*(1 if i>0 else -1) for i in row],3))
              for row in rows]
        rng.shuffle(rows)
    return rows


def disconnected(sign,yes,copies,group=False):
    M=[(0,1,2)*copies]*2+[(3,4)*copies]*2
    if group:
        M=list(map(sorted,M))
    return sample(sign,M,range(2 if yes else 3))


def encode_json(cert):
    return json.dumps(cert,sort_keys=True,separators=(',',':')).encode()


def wrong(rows,cert):
    try:
        verify(rows,cert)
    except ValueError:
        return True
    return False


def check(rows,good,subset,attack=False):
    verdict,_,log=read(rows)
    assert verdict=='empty' and log[-1][0]=='Hall'
    valid,w,_=read(good)
    assert valid=='verified' and all(any(w[abs(x)]==(x>0) for x in row) for row in good)
    assert compile_hall(good) is None
    cert,report=compile_hall(rows)
    m=report['cut'][1]
    if subset:
        assert report['required']<=report['places'] and m<report['places']
        assert report['absent']>0
    assert report['cut']==(m+1,m)
    assert report['pairs']==m*m*(m+1)//2
    assert report['depth']==(m-1).bit_length()
    data=encode_json(cert)
    recovered=json.loads(data)
    result=verify(rows,recovered)
    assert result['depth']==report['depth'] and result['added']==report['definitions']
    assert result['operations']<=report['all_operations']
    # The same gates extend the other child's actual satisfying word.
    assert lift_word(good,w,recovered) and wrong(good,recovered)
    if attack:
        bad=deepcopy(recovered)
        bad['gates'][0][1]=bad['gates'][0][3]
        assert wrong(rows,bad)
        bad=deepcopy(recovered)
        bad['steps'][0][0][1][0]=[1,1,1,1]
        assert wrong(rows,bad)
        bad=deepcopy(recovered)
        bad['steps'][-1]=[[0,[[]]]]
        assert wrong(rows,bad)
        bad=deepcopy(recovered)
        bad['steps'][0][0][0]=1<<30
        assert wrong(rows,bad)
    print('input,required,places,cut,axes,pivots,absent,pairs,AND,XOR,clauses,depth,rows,ops,bytes',
          len(rows),report['required'],report['places'],report['cut'],report['axes'],
          report['local_pivots'],report.get('absent',0),report['pairs'],report['gates']['and'],
          report['gates']['xor'],result['added'],result['depth'],result['lines'],
          result['operations'],len(data),sha256(data).hexdigest()[:16],flush=True)
    return report,result


def run():
    for sign in (0,1):
        for flip in (False,True):
            r,v=check(connected(sign,False,flip),connected(sign,True,flip),True,True)
            assert r['cut']==(4,3) and v['depth']==2
            assert r['absent']==11 and r['local_pivots']==104
            if not flip:
                assert r['required']==4 and v['added']==818
        for copies in (1,2):
            r,v=check(disconnected(sign,False,copies),disconnected(sign,True,copies),True)
            assert r['cut']==(3,2) and r['axes']==10*copies
            assert r['local_pivots']==(46 if copies==1 else 214)
        check(disconnected(sign,False,2,True),disconnected(sign,True,2,True),True)
    for k in range(2,6):
        for sign in (0,1):
            bad=fixture(k,1,sign)[3]
            good=fixture(k,0,sign)[3]
            r,v=check(bad,good,False)
            assert r['cut']==(k+1,k)
    for sign in (0,1):
        rows=encode(8,[{3,12,48,192}],sign,14)[0]
        assert len(rows)==35 and read(rows)[0]=='outside'
        assert compile_hall(rows) is None
    assert compile_hall([(1,2,3)]) is None and compile_hall([(0,1,-1)]) is None


if __name__=='__main__':
    run()
