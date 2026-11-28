"""Compute parity consequences of demand truth tables on an affine domain."""

from itertools import combinations

from affine_orbit_tests_for_native_pair_merges import echelon, insert, parity, solutions
from one_free_and_two_pinned_classes_of_native_clauses import compile_monotone
from predicting_active_signs_from_the_projected_implication_loss import Pinned, bit, costs, orient


def local(word, scope):
    return sum(bit(word,i)<<j for j,i in enumerate(scope))


def lift(mask, scope):
    return sum(bit(mask,j)<<i for j,i in enumerate(scope))


def all_in_flat(offset, generators):
    points = [offset]
    for g in echelon(generators).values():
        points += [x^g for x in points]
    return points


def aggregate(tabs, selected):
    scope = sorted(set().union(*(set(tabs[i][0]) for i in selected)))
    tables = [([scope.index(v) for v in tabs[i][0]],tabs[i][1]) for i in selected]
    values = [sum(t[local(a,S)] for S,t in tables) for a in range(1<<len(scope))]
    return scope, values


def closure(n, tables, initial=()):
    eqs = echelon(initial)
    dims = []
    while True:
        space = solutions(list(eqs.values()), n)
        if not space:
            return [], dims
        x0,*other_points = space
        dirs = [x^x0 for x in other_points]
        dims.append(len(dirs))
        previous = len(eqs)
        exact = True
        for scope,tab in tables:
            proj = all_in_flat(local(x0,scope), [local(v,scope) for v in dirs])
            kept = [p for p in proj if not tab[p] and not tab[~p]]
            if not kept:
                return [],dims
            if len(kept) == len(proj):
                continue
            exact = False
            y0 = kept[0]
            directions = echelon(y0^x for x in kept[1:])
            for form in range(1,1<<len(scope)):
                if all(not parity(form&v) for v in directions.values()):
                    insert(eqs,(lift(form,scope)<<1)|parity(form&y0))
        if len(eqs) == previous:
            return ([x0,*dirs] if exact else None), dims


def to_pinned(rows):
    types,out,_,_ = compile_monotone(rows)
    guards = [i for i,t in enumerate(types) if t==0]
    idx = {g:j for j,g in enumerate(guards)}
    f=Pinned(len(guards))
    for row in out:
        sites=[abs(x)-1 for x in row]
        face=tuple(types[x] for x in sites)
        i,j,k=sites
        if face == (0,1,2):
            f.work.append((idx[i],j,k))
        elif face == (0,1,3):
            f.ab.append((idx[i],j))
        elif face == (0,2,3):
            f.ac.append((idx[i],j))
        else:
            assert face==(1,2,3)
            f.demands.append((i,j))
    return f


def example():
    f=Pinned(4)
    f.work=[(1,0,1),(3,2,3),(2,4,5),(3,6,7)]
    for row in [(2,8,3),(0,2,7),(0,4,9),(1,4,5),(1,6,1)]:
        f.packet(*row)
    tabs=f.tables()
    space,dims=closure(f.n,tabs)
    vals=[f.loss(x) for x in range(16)]
    assert dims==[4,2,1] and set(all_in_flat(space[0],space[1:])) == {3,12}
    assert {i for i,v in enumerate(vals) if not v} == {3,12}
    sym=[(s,[v+t[~i] for i,v in enumerate(t)]) for s,t in tabs]
    assert orient(4,costs(tabs)) is None and orient(4,costs(sym)) is None
    assert costs(tabs)[0,1] == (1,1)
    sc = costs(sym)
    assert all(sc[ij][0] and not sc[ij][1] for ij in ((0,2),(0,3),(2,3)))
    print("four-guard packet cell: affine dimensions", dims, "and both Hessian tests fail")


def verify_random():
    from random import Random
    rnd = Random(74813)
    exact,undecided,empty = 0,0,0
    for _ in range(120):
        n=5
        tables=[]
        for _ in range(6):
            scope=sorted(rnd.sample(range(n),rnd.randrange(1,5)))
            values=[int(rnd.randrange(7)==0) for _ in range(1<<len(scope))]
            tables.append((scope, values))
        true_set = {word for word in range(1<<n)
                    if all(not tab[local(word,s)] and not tab[~local(word,s)] for s,tab in tables)}
        found, dims = closure(n,tables)
        if found is None:
            undecided += 1
            continue
        if not found:
            assert not true_set
            empty += 1
        else:
            actual = all_in_flat(found[0],found[1:])
            assert set(actual)==true_set
            for mask in range(1<<n):
                if all(not parity(mask&v) for v in found[1:]):
                    assert len({parity(mask&x) for x in true_set})==1
            exact += 1
    print(f"120 arbitrary local systems: {exact} exact flats, {empty} refutations, {undecided} unresolved")


if __name__ == '__main__':
    example()
    verify_random()
