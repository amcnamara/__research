"""Price an adaptively selected terminal at the signed odd-power address."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as F
from functools import partial
from itertools import product

from four_shifted_failure_lists_on_a_signed_address import (
    START, CHANGES, ROWS, failed, literal, parity, score, sign, source, word,
)

TERMINALS = (START+13,START+18)
# The first two base terminals are 0,1, and the remaining three sum to one.
SCORES = [score(CHANGES[j],0) for j in (4,5)]
assert SCORES==[F(1,8),F(-1,8)] and all(CHANGES[j]&4 for j in (4,5))


def values(a,b):
    return parity(a&3),1^parity(b&3)


def corrected(t,read):
    low = 1^t[0]^t[1]
    return SCORES[low]*sign(t[read])


def replace(t,read,index):
    return sum(corrected((t[0],v) if index else (v,t[1]),read) for v in (0,1))/2


def comparison():
    totals = Counter()
    for a,b in product(range(16),repeat=2):
        _,w,z,_ = source(a^b,b)
        t = values(a,b)
        assert t==tuple((w>>(site-1))&1 for site in TERMINALS)
        assert z==20^(t[0]^t[1]^1)
        read = int(1 in failed(word(a),ROWS))
        assert read==(a in (1,9))
        current = corrected(t,read)
        for j in range(2):
            totals['fixed',j] += corrected(t,j)
            totals['group',j] += (read!=j)*(current-replace(t,read,j))
        totals['real'] += current
        totals['replace_free'] += replace(t,read,1-read)
        totals['replace_read'] += replace(t,read,read)
        totals['wrong_terminal'] += current-replace(t,read,read)
    means = {k:v/256 for k,v in totals.items()}
    assert means['fixed',0]==means['fixed',1]==means['replace_free']==means['wrong_terminal']==0
    assert means['group',0]==means['replace_read']==means['real']==F(1,64)
    assert means['group',1]==0
    print('all 256',means,flush=True)


def physical(a,b,tags,col,wa,wb,report):
    read = int(1 in report)
    tap = TERMINALS[read]
    site = tags[2,2]
    def bit(w,k):
        literal = col[k]
        return ((w>>(abs(literal)-1))&1)^(literal<0)
    saved = []
    for w in (wa,wb):
        assert tuple(bit(w,k) for k in TERMINALS)==values(a,b)
        diag = sum(bit(w,tags[i,i])<<i for i in range(8))
        saved.append((diag,bit(w,tap)&bit(w,site)))
    assert (saved[0][0]^saved[1][0])&4
    total = 0
    for j,change in enumerate(CHANGES):
        for r in range(256):
            mask = r ^ ((change&-change) if parity(r&change)^(j&1) else 0)
            x,y = (parity(mask&diag)^c for diag,c in saved)
            total += sign(x^y)
    assert F(total,2048)==corrected(values(a,b),read)
    print('measured',a,b,'tap',read,col[tap],col[site],F(total,2048),flush=True)


if __name__=='__main__':
    parser = ArgumentParser()
    parser.add_argument('--literal',action='store_true')
    comparison()
    if parser.parse_args().literal:
        for a,b in ((0,0),(2,1),(1,0),(9,1)):
            literal(a^b,b,observe=partial(physical,a,b))
