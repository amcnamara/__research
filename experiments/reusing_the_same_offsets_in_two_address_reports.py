"""Named old failures at shared shifts of one genuine power input."""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import partial
from itertools import product
from random import Random

from checking_eight_equal_gains_on_the_signed_public_diagonal import (
    circuit, make_source, parity, rename, relabel, satisfied,
)
from reading_a_free_suffix_after_the_hidden_odd_powers import B, PAD, ternary
from what_the_joint_masks_of_reprinted_root_measurements_reveal import CHANGES, score, sign

START = 9+B
NAMES = (START,START+1,START+2,START+3,PAD)


def cell():
    a,b,c,d,e = NAMES
    return [(i*a,i*b,j*c) for i,j in product((1,-1), repeat=2)] + [
        (a,c,d), *[(i*c,j*d,k*e) for i,j,k in product((1,-1),repeat=3)
                   if (i,j,k)!=(1,1,1)]
    ]


def failed(word, clauses):
    return tuple(j for j,c in enumerate(clauses)
                 if not any(word[abs(x)] == (x>0) for x in c))


def short(word):
    return {v:(word>>i)&1 for i,v in enumerate(NAMES)}


def fixture(u=0, v=0):
    rows,old,z,m = make_source(1,first_row_delta=(u^v)<<1, second_row_delta=v<<1)
    for i,name in enumerate(NAMES[:4]):
        for c in ternary((name if i==0 else -name,), PAD):
            rows.remove(c)
    rows.extend(cell())
    assert satisfied(rows,old,old)
    return rows,old,z,m


def classes():
    reports = [failed(short(x),cell()) for x in range(16)]
    assert [x for x in range(32) if not failed(short(x),cell())]==[1]
    assert len(set(reports))==13
    shifts = [sum(reports[x]==reports[x^d] for x in range(16))
              for d in range(1,16)]
    assert shifts == [0,0,6]+[0]*12
    print('cell',len(set(reports)),Counter(Counter(reports).values()),shifts)
    return reports


def measure(reports):
    for r in range(1,5):
        total = Counter()
        # Translate the whole tuple so the first offset is zero and
        # then restore each of the two possible first b-coefficients.
        for rest in product(range(16),repeat=r-1):
            offsets = (0,*rest)
            parts = defaultdict(list)
            for x in range(16):
                parts[tuple(reports[x^v] for v in offsets)].append(x)
            optimum = {}
            for target in (1,3):
                a = sum(abs(sum(sign(x&target) for x in cl))
                        for cl in parts.values())
                optimum[target] = F(a,16)
            assert optimum[3] == 1
            total[0] += optimum[1]
            total[1] += optimum[1]**2
            total[2] += (optimum[1]**2+optimum[3]**2)/2
        first,second,moving = [total[i]/16**(r-1) for i in range(3)]
        assert first == 1-F(3,8)**r
        assert second == 1-F(15,8)*F(3,8)**r + F(3,8)*F(1,4)**r
        assert moving == (1+second)/2
        assert second > first**2 or r==1
        print('shared',r,first,second,moving,'independent square',first**2)
        if r==1:
            assert (second,moving)==(F(25,64),F(89,128))


def literal(u,v):
    source = partial(fixture,u,v)
    _,_,z,_ = source()
    f, old = circuit(400,source=source)
    n, unrenamed = f.full()
    col, rows = rename(n,unrenamed,Random(847))
    a,b = [relabel(w,col) for w in f.pair(old)]
    assert a != b and satisfied(rows,a,b)
    def signed(clause):
        return tuple(sorted(col[abs(k)]*(1 if k>0 else -1) for k in clause))
    wanted = set(map(signed,cell()))
    # Select the actual numbered occurrences of the twelve designated rows.
    sub = {}
    names = {abs(col[x]) for x in NAMES}
    for i,c in enumerate(rows):
        if abs(c[0]) in names and tuple(sorted(c)) in wanted:
            sub.setdefault(tuple(sorted(c)),i)
    assert sub.keys()==wanted
    keys = [sub[signed(c)] for c in cell()]
    def observed(y):
        w = {abs(col[k]):(b ^ (col[k]<0)) for k,b in short(y).items()}
        return failed(w,[rows[i] for i in keys])
    assert all(observed(x)==failed(short(x),cell()) for x in range(16))
    change = sum(((a^b)>>(abs(col[f.tags[i,i]])-1)&1)<<i for i in range(8))
    assert change == CHANGES[z&7]
    base = make_source(1)[2]
    assert z == base ^ (u&1)
    gain = score(change,base&1)
    print('raw',u,v,observed(u^v),z,change,gain,n,len(rows),flush=True)
    return observed(u^v), gain


def original():
    for v in (0,2):
        u = 5^v
        tag,g = literal(u,v)
        other,h = literal(u^3,v)
        assert tag==other and g==-h
        assert (g*sign(u&v)==h*sign((u^3)&v)) == (v==2)


if __name__ == '__main__':
    parser = ArgumentParser()
    parser.add_argument('--literal',action='store_true')
    options = parser.parse_args()
    measure(classes())
    assert all(fixture(i,j)[2] == (make_source(1)[2]^(i&1))
               for i,j in product(range(16), repeat=2))
    if options.literal:
        original()
