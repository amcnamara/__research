"""Four stopping laws and joint reads of actual public clause slots."""
from itertools import product, combinations
from collections import Counter
from fractions import Fraction
from degree_of_a_common_planted_column_factor import walsh
from forced_public_choices_in_two_activation_halves import (
    Layout, Public, matching_masks, one_probe, quadratic_probe, receive
)


def parity_test():
    sides=[sum(1<<i for i in I) for I in combinations(range(8),2)]
    laws=[[i | j<<8 for i,j in product(sides,repeat=2) if (i&j).bit_count()==h] for h in (0,1)]
    assert list(map(len,laws))==[420,336]
    table=[]
    for law in laws:
        freq=[0]*(1<<16)
        for u in law:
            freq[u]+=1
        table.append(walsh(freq))
    pairs=Counter(zip(*table))
    det=max(abs(x*v-y*u) for x,y in pairs for u,v in pairs)
    tv=Fraction(det,2*420*336)
    print("responses",len(pairs),"det",det,"best success",(1+tv)/2)
    # Bit one means the queried side differs at this coordinate.
    # Choose a side and coordinate uniformly. Predict that side on zero.
    # Each half contributes to success for exactly 6 or 4 coordinates.
    assert (1+tv)/2 == Fraction(5,8)
    assert sum(pairs.values())**2 == 2**32
    for h, law in enumerate(laws):
        assert {((u & 255) ^ (u >> 8)).bit_count() for u in law} == {4-2*h}
    return sides, laws

def passes(row, word):
    return any(word[abs(i)-1] == int(i > 0) for i in row)


def exhaustive(p, layout, sides, laws):
    # Reconstruct all 16 address words from the literal common body only.
    base = {w for w in product((0,1), repeat=15) if all(passes(r, w) for r in layout.base)}
    assert len(base) == 16
    assert base == {layout.word((), b, j) for b in range(2) for j in range(8)}
    masks = {}
    slots = list(layout.banks())
    assert len(slots) == len({p.order[c] for _,_,_,c in slots}) == 32
    for owner, b, j, c in slots:
        omitted = {w for w in base if not passes(c, w)}
        assert omitted == {layout.word((), b, j)}
        masks[owner,b,j] = 1 << p.order[c]

    # Read every half of each cardinality, including coincident pairs.
    # The slot sets of the halves are disjoint. Each count is independent
    # of all the other half's rows, by the literal test above.
    outcomes = Counter()
    for b in range(2):
        for a,d in product(sides, repeat=2):
            mask = p.mask(layout.base)
            for owner,x in enumerate((a,d)):
                for j in range(8):
                    if not (x>>j & 1):
                        mask |= masks[owner,b,j]
            rows, pins = p.decode(p.trial(mask, 0, b))
            assert pins == {1:b}
            got = {w for w in base if w[0] == b and all(passes(r, w) for r in rows)}
            assert got == {layout.word((), b, j) for j in range(8) if (a & d) >> j & 1}
            outcomes[b,len(got)] += 1
            assert quadratic_probe(p, layout, b, 255, mask) == len(got) % 2
    assert outcomes == {(b,h):n for b in range(2) for h,n in enumerate((420,336,28))}
    cells = Counter()
    for (h0,f0),(h1,f1) in product(enumerate(laws),repeat=2):
        for u,v in product(f0,f1):
            x,y = ((u & 255) ^ (u >> 8)), ((v & 255) ^ (v >> 8))
            if h0 != h1:
                success = 8 - x.bit_count() + y.bit_count()
                if h1:
                    success = 16 - success
                assert success == 10
            cells[h0,h1] += 1
    assert sum(cells.values()) == 571536
    print("half counts", sorted(outcomes.values()), "joint laws", sorted(cells.items()))


def deny(p, history, trials):
    try:
        receive(p, history, trials)
    except ValueError:
        return
    raise AssertionError("accepted damaged record")


def examples(k, history, tail):
    q = len(history)
    p = Public(10*k - 5 + tail + q)
    lay = Layout(p.n, q)
    assert lay.k == k
    m = lay.m
    t = m//4
    x = (1<<t)-1
    bank = [(((1<<t)-1)<<t), 1 | (((1<<(t-1))-1)<<t)]
    totals = []
    for h0,h1 in product(range(2), repeat=2):
        # Different halves use a different permutation of the public names.
        rev = lambda a: int(format(a, "0"+str(m)+"b")[::-1], 2)
        sets = ((x, rev(x)),(bank[h0], rev(bank[h1])))
        assert all(w.bit_count() == t for pair in sets for w in pair)
        activation = lay.assemble(p,sets)
        trials = [p.trial(activation, q, b, history) for b in range(2)]
        views = [p.decode(s)[0] for s in trials]
        assert all(matching_masks(lay, r) == sets for r in views)
        accepted = receive(p, history, trials)
        assert set(accepted) == {b for b,h in enumerate((h0,h1)) if h}
        for b, word in accepted.items():
            assert all(passes(r,word) for r in views[b])
            assert word[:q+1] == history + (b,)
            assert word == lay.word(history, b, m-1 if b else 0)
            assert all(p.project(trials[b],word))
        totals.append(len(accepted))
        for b,h in enumerate((h0,h1)):
            # Slice the diagonal mixed matrix into ranks of size at most t.
            pieces = [((1<<min(t,m-j))-1)<<j for j in range(0,m,t)]
            assert sum(quadratic_probe(p,lay,b,u,activation) for u in pieces) % 2 == h
        if h0 != h1 and k == 2:
            assert sum(one_probe(p,lay,activation,c,s) == h1
                       for c in (0,1) for s in range(256)) == 384
    deny(p, history, trials[::-1])
    deny(p, history, [trials[0],p.trial(activation ^ 1,q,1,history)])
    damage = activation ^ p.mask([next(iter(lay.base))])
    deny(p, history, [p.trial(damage,q,b,history) for b in (0,1)])
    assert totals == [0,1,1,2]
    print("public", p.n, q, len(lay.base), len(p.clauses), len(trials[0][3]), totals)


def many_hits(p, layout):
    # Any nonempty intersection, including every even size. If both
    # sides have hits the trial is flexible and needs no accuracy promise.
    for b in (0,1):
        for r in range(1,9):
            live = (1<<r)-1
            sets = ((255,255), (live,0) if b == 0 else (0,live))
            act = layout.assemble(p,sets)
            assert quadratic_probe(p,layout,b,255,act) == r%2
            assert sum(one_probe(p,layout,act,c,s) == b
                       for c in (0,1) for s in range(256)) == 384
    print("arbitrary multiplicity: all 16 clocks give 384/512")


if __name__ == "__main__":
    sides, laws = parity_test()
    p, l = Public(15), Layout(15,0)
    exhaustive(p,l,sides,laws)
    many_hits(p,l)
    for k, history, tail in [(2,(),0), (2,(1,0,1),6), (3,(0,),1), (4,(),0)]:
        examples(k,history,tail)
