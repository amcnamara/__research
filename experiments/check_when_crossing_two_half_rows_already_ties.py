"""First, easier control. A basis change alone can hide or expose the global rows."""
from collections import Counter
from random import Random

from centered_integer_from_arbitrary_projected_charge_rows import (
    acquire, difference_screen,
)
from check_repeated_terms_against_fourteen_total_vectors import change_basis
from signed_directions_in_several_numbered_field_rows import propagate


def trial(n, seed):
    rng = Random(seed)
    pools = [list(range(133)), list(range(133,253))]
    pools += [list(range(253+120*i,373+120*i)) for i in range(n)]
    orient = {i:rng.choice((-1,1)) for p in pools for i in p}
    ids = list(orient)
    rng.shuffle(ids)
    systems = {}
    for q in (3,5):
        raw = [{i: 2 if q == 5 and i in pools[1] else 1 for i in ids}]
        for p in pools[2:]:
            raw.append(dict.fromkeys(p[:60] if q == 3 else p[:30]+p[60:90], 1))
        def convert(a, off):
            return {(i,): v*orient[i] for i,v in a.items()} | {
                (): off+sum(v for i,v in a.items() if orient[i] < 0)}
        systems[q] = [convert(a, int(j == 0)) for j,a in enumerate(raw)]
    fields = change_basis(systems, seed)

    def options(tables, length, ids, coeff):
        d = dict(zip(ids, coeff, strict=True))
        lo = hi = sum(a for i,a in d.items() if orient[i]<0)
        for p in pools:
            w = sorted(d[i]*orient[i] for i in p)
            lo += sum(w[:60])+sum(min(0,x) for x in w[60:-60])
            hi += sum(w[-60:])+sum(max(0,x) for x in w[60:-60])
        return range(lo,hi+1)

    missed = difference_screen(None,len(ids),fields,ids,options)
    w, r = acquire(fields,ids,full=False)
    neg = sum(max(0,-e) for e in w)
    assert missed == any(all((x+neg)%q == r[q] for q in r) for x in options(None,0,ids,w))
    log = {}
    assert propagate(fields,ids,log) is None
    assert log['reason'] == 'not in the row space'
    return missed


if __name__ == '__main__':
    for n in (1,3,6):
        stats = Counter(trial(n,i) for i in range(12))
        assert stats[True] == (10 if n == 1 else 12)
        print(n, 'wrong marker retained by both', stats[True], 'of', stats.total())
