"""Small reversible two-layer CSP tables on a free C2 alphabet and one fixed point."""
from itertools import product
from random import Random


def flip(word):
    return tuple(x if x == 0 else (x + 1 if x % 2 else x - 1) for x in word)


def rep(word):
    return min(word, flip(word))


def complete(partial, arity):
    points = list(product(range(21), repeat=arity))
    zero = (0,) * arity
    orbits = sorted({rep(x) for x in points if x != zero})
    src = [x for x in orbits if x not in partial]
    used = {rep(x) for x in partial.values()}
    dst = [x for x in orbits if x not in used]
    assert len(src) == len(dst) >= 2
    table = {**partial, **dict(zip(src, dst))}
    positions = {x:i for i,x in enumerate(orbits)}
    perm = [positions[rep(table[x])] for x in orbits]
    seen = set()
    swaps = 0
    for i in range(len(perm)):
        if i not in seen:
            j = i
            while j not in seen:
                seen.add(j)
                swaps += 1
                j = perm[j]
            swaps -= 1
    if swaps % 2:
        x,y = src[-2:]
        table[x],table[y] = table[y],table[x]
    if sum(table[x] != rep(table[x]) for x in orbits) % 2:
        table[src[-1]] = flip(table[src[-1]])
    ans = {zero:zero}
    for x,y in table.items():
        ans[x], ans[flip(x)] = y, flip(y)
    assert len(ans) == len(set(ans.values())) == len(points)
    return ans


def gates(arity, allowed, test=False):
    data = [(1,2),(3,4)]  # input and final values may share names in this toy
    clean = [(5,6),(7,8)]
    garbage = range(15,21) if test else range(9,15)
    candidates = iter(sorted({rep(w) for w in product(garbage,repeat=arity)}))
    cap = (0,1,2,3,4)
    tab = {}
    for x in sorted({rep(w) for w in product(cap,repeat=arity)} - {(0,)*arity}):
        hit = None
        for assignment in allowed:
            for frame in (0,1):
                if x == tuple(data[b][frame] for b in assignment):
                    hit = tuple(clean[b][frame] for b in assignment)
        tab[x] = hit if hit else next(candidates)
    full = complete(tab, arity)
    return full


def main():
    rng = Random(4905)
    counts = 0
    for d in (1,2,3):
        pats = list(product(range(2),repeat=d))
        broad = gates(d,[tuple([b]*d) for b in (0,1)])
        broadcasts = {broad[w] for w in product((0,1,2,3,4),repeat=d)}
        assert all(not any(x in range(15,21) for x in w) for w in broadcasts)
        counts += len(broad)
        for _ in range(8):
            allowed = [s for s in pats if rng.randrange(2)]
            tab = gates(d,allowed,True)
            good = {tab[w] for w in product((0,1,2,3,4),repeat=d)}
            actual = {w for w in good if all(x in (5,6,7,8) for x in w)}
            assert actual == {tuple(5+2*b+frame for b in s)
                              for s in allowed for frame in (0,1)}
            assert broadcasts & good == ({(0,)*d} | {tuple([5+2*b+f]*d) for b in (0,1) for f in (0,1) if tuple([b]*d) in allowed})
            counts += len(tab)
    # Exhaustively join three broadcast and three factor blocks on a hexagon.
    # A zero or clean occurrence is the only common label of the two palettes.
    trials = 0
    for _ in range(32):
        rels = [{p for p in product(range(2),repeat=2) if rng.randrange(2)} for _ in range(3)]
        accepted = 0
        for words in product((0,5,6,7,8), repeat=3):
            valid = True
            for j in range(3):
                u,v = words[j],words[(j+1)%3]
                ok = (u,v) == (0,0) or (u and v and (u-v) % 2 == 0
                                        and ((u-5)//2,(v-5)//2) in rels[j])
                valid = valid and ok
            accepted += int(bool(valid))
        expected = sum(all((s[j],s[(j+1)%3]) in rels[j] for j in range(3))
                       for s in product(range(2),repeat=3))
        assert accepted == 1+2*expected
        trials += 1
    print(f"{counts} entries in completed equivariant gate permutations, "
          f"{trials} connected intersection counts with the free frame and fixed point")


if __name__ == "__main__":
    main()
