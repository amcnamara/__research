"""No hidden bit supplied. All uses of solutions are after construction."""
from collections import Counter
from itertools import combinations, product
from random import Random

from a_common_parity_for_public_clause_resets import Indexed
from adding_binary_indicators_before_choosing_the_public_bit import rename, relabel, shorten
from finding_two_conditional_extensions_before_setting_a_public_bit import (
    background, close, guess, many, reaches, read, solve, together,
)
from forced_public_choices_in_two_activation_halves import ternary
from recovering_a_witness_from_an_unsigned_public_duration import ok
from testing_public_exchange_directions_after_hidden_gates import unique


def tree(copies,selected):
    p=8*copies
    roots=3
    n=2*p
    rows=[tuple(v+(8*j if v>0 else -8*j) for v in c)
          for j in range(copies) for c in unique()]
    x=sum(85<<(8*j) for j in range(copies))
    move=0
    for i in range(p):
        t=p+1+i
        e=i+1 if (x>>i&1)==int(i==selected) else -i-1
        if i<roots:
            rows.extend(ternary((-t,e),n))
        else:
            parent=p+1+(i-roots)//2
            rows.extend(ternary((-parent,t),n))
            rows.append((-t,parent,e))
        if i==selected or (i>=roots and move>>(parent-1)&1):
            move|=1<<(t-1)
    words=[x,x|move]
    assert all(ok(rows,w) for w in words)
    if copies==1:
        assert [x|u<<p for u in range(1<<p) if ok(rows,x|u<<p)]==words
    return n,rows,words


def hidden():
    rng=Random(6126)
    for copies in (1,2,4):
        sizes=Counter()
        spans=Counter()
        for j in range(8*copies):
            n,rows,W=tree(copies,j)
            col,F=rename(n,rows,rng)
            idx=Indexed(set.union(*shorten(F)))
            w=[relabel(v,col) for v in W]
            assert all(ok(F,v) for v in w)
            diff=w[0]^w[1]
            sizes[diff.bit_count()]+=1
            for reverse in (False,True):
                patterns=reaches(idx)
                if reverse:
                    patterns.reverse()
                common,proof=close(idx,patterns)
                basis=[sum(1<<(t-1) for t in d) for _,d in proof]
                assert diff in basis, (j,n,proof,common)
                if not reverse:
                    spans[len(proof)]+=1
                for _ in range(4):
                    mask=solve(n,proof,rng.getrandbits)
                    assert (mask&diff).bit_count()%2
            assert (read(n,F,rng.getrandbits,combine=False)&diff).bit_count()%2
        print("hidden",n,len(F),"distance",sorted(sizes.items()),
              "equations",sorted(spans.items()),flush=True)


def changed():
    """One extra signed clause. The old assignments have not changed."""
    stats=Counter()
    rng=Random(421)
    for copies in (1,2):
        for j in range(8*copies):
            n,rows,W=tree(copies,j)
            for sign in (-1,1):
                extra=(-n//2-1,-n//2-2,7*sign)
                assert all(ok([extra],w) for w in W)
                col,F=rename(n,rows+[extra],rng)
                w=[relabel(x,col) for x in W]
                assert all(ok(F,x) for x in w)
                diff=w[0]^w[1]
                idx=Indexed(set.union(*shorten(F)))
                alone=reaches(idx)
                for level,bank in enumerate((alone,together(alone))):
                    common,proof=close(idx,bank)
                    directions=[sum(1<<(v-1) for v in d) for _,d in proof]
                    hit=diff in directions
                    if not hit:
                        # A fresh nonpivot bit in the actual difference
                        # pairs the fair tapes on this branch.
                        assert common is not None
                        assert all(not diff>>(v-1)&1 for v in map(abs,common))
                        toggle=diff&-diff
                        a,b=(solve(n,proof,lambda _:v) for v in (0,toggle))
                        assert ((a^b)&diff).bit_count()%2
                    stats[n,level,hit]+=1
                    assert not level or hit
                assert (read(n,F,rng.getrandbits)&diff).bit_count()%2
    print("with extra clause",sorted(stats.items()),flush=True)


def triangle():
    rng=Random(6)
    for invert in (1,-1):
        n,F,W=tree(2,2)
        F += [(-n//2-i-1,-n//2-j-1,7*invert) for i,j in combinations(range(3),2)]
        col,rows=rename(n,F,rng)
        w=[relabel(v,col) for v in W]
        assert all(ok(rows,u) for u in w)
        idx=Indexed(set.union(*shorten(rows)))
        bank=reaches(idx)
        plus=together(bank)
        seen,proof=close(idx,plus)
        assert not seen and not proof
        global_values=background(idx,bank)
        seen,proof=close(idx,bank+global_values)
        assert len(proof)==16
        diff=w[0]^w[1]
        assert read(n,rows,rng.getrandbits)&diff
        assert all((read(n,rows,rng.getrandbits)&diff).bit_count()%2 for _ in range(2))
        print("triangle",invert,len(plus),len(global_values),len(proof),flush=True)


def hidden_consequence():
    """All three root clauses hold by the hidden payload. Disentangle
    failure to certify the placements from the fallback sign."""
    rng=Random(4314)
    sizes=Counter()
    for j in range(16):
        n,F,W=tree(2,j)
        F+=[(17+i,5,6) for i in range(3)]
        col,rows=rename(n,F,rng)
        w=[relabel(x,col) for x in W]
        assert all(ok(rows,x) for x in w)
        idx=Indexed(set.union(*shorten(rows)))
        assert not many(idx,n.bit_length())
        bank=reaches(idx)
        bank+=background(idx,bank)+together(bank)[len(bank):]
        known,proof=close(idx,bank)
        assert known==frozenset() and not proof
        full=w[0]^w[1]
        D=sorted({sum(1<<(v-1) for v in set(map(abs,A-B))) for _,A,B in bank})
        width=1<<(len(D)-1).bit_length()
        assert full in D
        # Test the actual odd-mask map. The second seed differs in a
        # coordinate witnessing unequal linear forms, when there is one.
        hits=0
        for t in range(width):
            d=D[t] if t<len(D) else 0
            residue=full^(d if d and (d&-d)&full else 0)
            for initial in (0,residue&-residue):
                tape=iter((initial,t))
                a=guess(n,bank,lambda _: next(tape))
                hits+=(a&full).bit_count()%2
        assert hits==width+1
        sizes[len(D),width,hits]+=1
    print("hidden consequence",sizes,flush=True)


if __name__=="__main__":
    hidden()
    changed()
    triangle()
    hidden_consequence()
