"""Test dependent old forms without presenting their names to the solver."""

from check_both_verified_words_at_one_more_wrong_prism_chain import (
    checked_pair,dense_word,image,packet)
from check_the_public_directions_before_restricting_a_mixed_system import (
    acquire,bits,decide,encode,linear_chart,mixed,polar,previous,read,units)
from filtering_a_hidden_binary_system_by_one_more_quadratic import filtered
from pinning_maximal_classes_of_affinely_hidden_binary_clauses import (
    maximal,polar_space,preserving)
from reading_switch_witnesses_at_the_actual_public_address_rows import (
    Field,Selector,probe,short_print)
from separating_one_mixed_quadratic_by_polar_minors import split


def system(s,cycle=False):
    X = units(s)
    step = 1 if cycle else 2
    forms = X+[X[i]|X[(i+1)%s] for i in range(0,s,step)]
    flags = [y<<s for y in units(len(forms))]
    T = [{x|y for x in bits(z)} for z,y in zip(forms,flags)]
    q = {0}|{3<<i for i in range(0,s,2)}
    return s+len(forms),mixed(T,q)


def crossing(s,sign,cycle=False):
    n,F = system(s,cycle)
    raw,mark = encode(n,linear_chart(n,F,37),sign,37,preserve=True)
    k,E,_,gates,free = acquire(raw)
    assert n==k and not free and len(F)==len(E)==1+n-s
    assert min(map(polar,E))>=s
    status,word,tr = read(raw)
    assert status=="verified"
    assert set(word)=={abs(l) for c in raw for l in c}
    assert all(any(word[abs(l)]==int(l>0) for l in c) for c in raw)
    assert all(step[:3]==("retract",n-i,len(E)-i) for i,step in enumerate(tr[:-1]))
    assert len(tr)==n-s+1 and tr[-1]==("terminal",s,1)
    print("dependent",n,cycle,sign,len(raw),len(word),gates,
          word[mark],[r[3] for r in tr[:-1]],flush=True)
    S = polar_space(n,E)
    assert maximal(n,preserving(n,S)) is None
    assert decide(n,E)[0]=="outside"
    alt,log = previous(n,E)
    if not cycle:
        assert alt is None
    T,q,m = split(n,E)
    assert m==(1<<len(E))-1 and maximal(n,preserving(n,polar_space(n,T))) is None
    assert filtered(n,T,q)[0] is None
    print("old candidate, trials, mask, split refusal",alt,len(log["trials"]),m,True)
    # The source mark is a polarity convention. The pair print has an extra y.
    selector = Selector(word,raw,sign)
    offset = 2*len(word)
    assert selector.variables[offset:offset+2]==bytes((1-sign,sign))
    probe(Field(selector.Q),selector)
    return selector.variables[offset+1]


def calls(tiny,forced):
    for sign,bit in enumerate(forced):
        short_print(tiny,sign,bit)
    # A separate consistent heavy shift. An unverified zero is not a bit.
    a,f,m,rows = tiny
    sigma = image(rows,dense_word(m,a.encode(a.outer.words[2,3])))
    ok,left,right,costs = checked_pair(m,f,rows,sigma,0*sigma)
    assert not ok and left[1]=="verified" and right[1]=="decline" and costs==[0]


if __name__=="__main__":
    forced = [crossing(8,sign) for sign in (0,1)]
    crossing(8,0,True)
    calls(packet(),forced)
