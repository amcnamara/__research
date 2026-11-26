"""Check conditional center choices and the bounded-extra-leaf decision."""
from itertools import combinations
from random import Random

from ordered_port_witnesses import echelon, remainder, units
from prime_moment_obstruction import image
from saturated_port_cuts import affine_fiber, count, legal


def check_star(rows, groups, labels, target):
    n = len(groups)
    leaves = list(range(1,n))
    columns = [[image(labels,u) for u in units(group)] for group in groups]
    all_leaves = echelon(c for i in leaves for c in columns[i])
    providers = leaves[:]
    for i in leaves:
        trial = [j for j in providers if i != j]
        if len(echelon(c for j in trial for c in columns[j])) == len(all_leaves):
            providers = trial
    hrows = {}
    for a,i in enumerate(providers):
        after = echelon(c for j in providers[a+1:] for c in columns[j])
        codes = [remainder(after,c) for c in columns[i]]
        hrows[i] = echelon(sum(u for u,c in zip(units(groups[i]),codes) if c >> bit & 1)
                           for bit in range(max(labels).bit_length()))
    center = list(units(groups[0]))
    allowed = [image(center,word) for word in range(1 << len(center))
               if not remainder(all_leaves, target ^ image(labels,image(center,word)))]

    def bad(y):
        marks = image(rows,y)
        return sum(bool(v) and not remainder(hrows[i],v) for i in providers
                   for v in [marks & groups[i]])

    brute = {x & groups[0] for x in range(1 << len(rows))
             if legal(rows,groups,x) and image(labels,x) == target}
    good = [y for y in allowed if not bad(y)]
    assert set(good) <= brute
    # Direct probabilities on the small checker, also verify affine-rank formulas.
    if allowed:
        base = allowed[0]
        center_directions = list(echelon(y ^ base for y in allowed).values())
        for i in providers:
            F = lambda y: image(rows,y) & groups[i]
            for testspace in (hrows[i], {}):
                fibers = affine_fiber([remainder(testspace,F(z)) for z in center_directions],
                                      remainder(testspace,F(base)))
                hits = 0 if fibers is None else 1 << len(fibers[1])
                assert hits == sum(not remainder(testspace,F(y)) for y in allowed)
    remaining = set(brute)
    excess = [j for j in leaves if j not in providers]
    for s in range(min(len(excess),len(providers))+1):
        for extra in combinations(excess,s):
            keep = groups[0] | sum(groups[j] for j in [*providers,*extra])
            recovered = {x & groups[0] for x in range(1 << len(rows)) if not x & ~keep
                         and legal(rows,groups,x) and image(labels,x) == target}
            remaining -= recovered
    assert not remaining
    return bool(brute), bool(good)


if __name__ == '__main__':
    rng=Random(4191)
    outcomes = [0,0,0]
    for _ in range(30):
        width, leaves = 2, 4
        groups = [3 << (2*i) for i in range(leaves+1)]
        rows = [0]*(width*(leaves+1))
        for i in range(1,leaves+1):
            for a in range(width):
                for b in range(width):
                    if rng.randrange(2):
                        rows[a] |= 1 << (2*i+b)
                        rows[2*i+b] |= 1 << a
        labels=[rng.randrange(8) for _ in rows]
        for target in range(8):
            accepted, good = check_star(rows,groups,labels,target)
            outcomes[int(accepted)+int(good)] += 1
    kernel_checks = 0
    for n in range(1,9):
        for b in range(1 << n):
            generators = [sum(1 << i for i in T) for size in (1,2) for T in combinations(range(n),size)
                          if sum((b >> i) & 1 for i in T) % 2 == 0]
            assert all(not ((w & b).bit_count() % 2) for w in generators)
            assert len(echelon(generators)) == n-bool(b)
            kernel_checks += 1
    rescues = 0
    for k in range(3,9):
        rho=k-1
        groups=[((1 << rho)-1) << (rho*i) for i in range(3)]
        labels=[1]+[1 << (i+1) for i in range(1,rho)]+([2]+[0]*(rho-1))*2
        rows=[0]*(3*rho)
        for i in range(rho):
            for b,j in [(1,i),(2,(i+1)%rho)]:
                rows[i] |= 1 << (b*rho+j)
                rows[b*rho+j] |= 1 << i
        lost = [r & (groups[0] | groups[1]) for r in rows[:2*rho]]
        assert count(lost,groups[:2],labels[:2*rho],3)==0
        assert count(rows,groups,labels,3)>0
        rescues += 1
    print(sum(outcomes),'star targets (rejection, auxiliary or noncertified center, certified center)',outcomes,
          ';',rescues,'sharp-deficit rescues and',kernel_checks,'affine kernel generator tests')
