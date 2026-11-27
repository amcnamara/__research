"""Exact contextual guard-balance controls using seed-free native conflict queries."""

from collections import Counter
from fractions import Fraction
from itertools import product

from learning_guard_clauses_from_raw_implications import bit, raw_loss
from learning_wide_guard_conflicts_at_growing_girth import cycles, native_query, search


def conditional_search(blocks, contexts):
    n = len(contexts)
    # One virtual prediction bit per (guard, earlier context). Choosing each by
    # its LP coordinate sign is the one-hot case of the sequential dot product.
    cells = {}
    for i, prior in enumerate(contexts,1):
        assert all(1 <= j < i for j in prior)
        for values in product((0,1),repeat=len(prior)):
            cells[i,values] = len(cells)+1
    records = {}
    def oracle(virtual):
        word = 0
        selected = {}
        for i,prior in enumerate(contexts,1):
            context = tuple(bit(word,j) for j in prior)
            selected[i] = cells[i,context]
            word |= bit(virtual,selected[i]) << (i-1)
        kind,out = native_query(blocks,{},range(1,n+1),word)
        if kind != 'clause':
            return kind,out
        cut = tuple((1 if l>0 else -1)*selected[abs(l)] for l in out)
        records[cut] = (word,out)
        return kind,cut
    kind, result = search(len(cells),oracle)
    if kind != 'balance':
        return kind,result,len(records)
    mass = Counter()
    signed = Counter()
    for cut,p in result.items():
        word,c = records[cut]
        mass[word] += p
        for l in c:
            i = abs(l)
            value = tuple(bit(word,j) for j in contexts[i-1])
            signed[i,value] += p*(1 if l>0 else -1)
    assert sum(mass.values())==1 and all(v==0 for v in signed.values())
    return kind,dict(mass),len(records)


if __name__ == '__main__':
    for n in (3,8,16):
        positive = tuple(range(1,n+1))
        blocks = cycles([positive,tuple(-i for i in positive)])
        baseline = conditional_search(blocks,[()]*n)
        assert baseline[:2] == ('balance',{0:Fraction(1,2),(1<<n)-1:Fraction(1,2)})
        contexts = [()]*n
        contexts[1] = (1,)
        kind, pair, calls = conditional_search(blocks,contexts)
        assert kind == 'word'
        guards,rights = pair
        assert 0 < guards < (1<<n)-1 and raw_loss(blocks,guards,rights)==0
        print(f'Width {n}: unconditional score {Fraction(n,2)}, one-bit context yields '
              f'an exact word (failed queries: {calls}).')
    patterns = [tuple(s*i for s,i in zip(signs,(1,2,3)))
                for signs in product((-1,1),repeat=3)]
    kind, mass, calls = conditional_search(cycles(patterns),[(),(1,),(1,2)])
    assert kind == 'balance' and mass=={w:Fraction(1,8) for w in range(8)}
    print(f'Full three-guard prefix contexts: all {calls} actual failures used; '
          'each of eight words has mass 1/8.')
