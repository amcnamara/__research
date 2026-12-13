"""Orient disconnected strict comparisons using transitivity across contacts."""
from collections import defaultdict
from itertools import permutations
from math import factorial, prod

from orienting_overlapping_ternary_paths_in_a_permuted_regular_prism import (
    require,Refusal)
from reading_the_repeated_tensor_incidence_on_two_permuted_shores import small_read


def implied(before,path):
    """Can any already ordered pair force this path? Its own end ties do not count."""
    yes = no = 0
    seen = ancestors = 0
    for group in path:
        mask = parents = 0
        for x in group:
            mask |= 1 << x
            parents |= before[x]
        yes |= seen & parents
        no |= ancestors & mask
        seen |= mask
        ancestors |= parents
    require(not (yes and no),"contradictory comparisons")
    return int(bool(yes)) - int(bool(no))


def force(before,path):
    prev = 0
    for group in path:
        for x in group:
            before[x] |= prev
        prev |= sum(1 << x for x in group)


def closure(before):
    for i in range(len(before)):
        m = 1 << i
        v = before[i]
        for j,b in enumerate(before):
            if b & m:
                before[j] = b | v
        require(not before[i]&m,"directed cycle")


def orders(before,names):
    bins = defaultdict(list)
    for i,b in enumerate(before):
        bins[b.bit_count()].append(i)
    groups = [bins[k] for k in sorted(bins)]
    require(prod(factorial(len(g)) for g in groups)<=4,"too many ties")
    for a,b in zip(groups,groups[1:]):
        require(all(before[j]&(1<<i) for i in a for j in b),"incomparable chains")
    out = [()]
    for group in groups:
        out = [prefix+suffix for prefix in out
               for suffix in permutations(names[i] for i in group)]
    return out+[p[::-1] for p in out]


def propagate(paths,labels,stats=None):
    """No guesses after a seed path, including when its strict overlap graph is disconnected."""
    names = sorted(labels)
    where = {x:i for i,x in enumerate(names)}
    pp = []
    for p in paths:
        flat = [x for g in p for x in g]
        require(len(p)>=2 and all(p) and len(set(flat))==len(flat) and
                set(flat)<=labels,"invalid path")
        pp.append(tuple(tuple(where[x] for x in g) for g in p))
    for start in sorted(range(len(pp)),key=lambda i:-len(pp[i])):
        before = [0]*len(names)
        force(before,pp[start])
        todo = [p for i,p in enumerate(pp) if i!=start]
        batches = [1]
        while True:
            closure(before)
            if not todo:
                if stats is not None:
                    stats["batches"] = batches
                return orders(before,names)
            decided,unknown = [],[]
            for p in todo:
                d = implied(before,p)
                if d:
                    decided.append(p[::d])
                else:
                    unknown.append(p)
            if not decided:
                break
            batches.append(len(decided))
            for p in decided:
                force(before,p)
            todo = unknown
    raise Refusal("no seed spans all orientations")


def read(rows,rhs,mark,stats):
    """Public entry. Keep the same affine and real tests on the original marked column."""
    def methods(paths,labels):
        return propagate(paths,labels,stats)
    return small_read(rows,rhs,mark,stats,orders_of=methods)
