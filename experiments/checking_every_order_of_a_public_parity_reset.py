"""Check all schedules on small proper prints, then two large layouts."""
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from random import Random

from a_common_parity_for_public_clause_resets import Indexed, Plan, prepare, trials
from adding_binary_indicators_before_choosing_the_public_bit import rename, relabel
from forced_public_choices_in_two_activation_halves import ternary
from recovering_a_witness_from_an_unsigned_public_duration import ok, parity_gate
from testing_public_exchange_directions_after_hidden_gates import unique
from testing_unequal_private_dimensions_on_two_signed_words import Guarded


def difference(words, n):
    a,b = words
    b ^= a
    return {j for j in range(1,n+1) if b>>(j-1)&1}


def check(p, diff):
    changed = [tuple(int(abs(v) in diff) for v in pins)
               for pins,fixed in p.steps if not diff.isdisjoint(map(abs,fixed))]
    if not changed:
        assert diff <= p.live
        return None
    (a,) = changed
    assert any(a) and diff <= p.removed
    # For each nonzero lane, test the actual mask. For zero use two
    # tapes paired by toggling the first different deleted address.
    if p.k == 1:
        assert len(diff & p.choose(lambda k:0))%2
        return a
    width = 1 << p.k
    count = 0
    tap = 1<<sorted(p.removed).index(min(diff))
    for lane in range(width):
        for extra in (0,tap):
            it = iter([lane,0,extra])
            chosen = p.choose(lambda k:next(it))
            count += len(diff & chosen)%2
    assert count == width+1
    return a


def all_paths(n, rows, k, diff):
    """All signed triggers in all maximal sequences, with multiplicity."""
    p = prepare(n, rows, k)
    @lru_cache(None)
    def recurse(live):
        idx = Indexed([c for c in p.clauses if all(abs(v) in live for v in c)])
        out = Counter()
        for pins in trials(live,k):
            values = idx.reset(pins)
            if values is None:
                continue
            moved = 0
            for j,v in enumerate(pins):
                if abs(v) in diff:
                    moved |= 1<<j
            S = set(map(abs,values))
            if S & diff:
                assert moved and diff <= S
            else:
                assert not moved
            for child,t in recurse(live-S).items():
                assert not moved or not child
                out[moved ^ child] += t
        if not out:
            return Counter({0:1})
        return out
    result = recurse(frozenset(p.live))
    hits = check(p.finish(),diff)
    assert (0 in result) == (hits is None)
    assert not (0 in result and len(result) > 1)
    return result


def exhaustive():
    possible = [tuple(i*s for i,s in zip(t,ss))
                for t in combinations(range(1,5),3) for ss in product((1,-1),repeat=3)]
    # All proper 4-name formulas with exactly one clause per scope can
    # never have only two solutions. Use the 3-name census and 4-name
    # uniformly sampled subsets of the 32 signed clauses.
    rng = Random(120013)
    found = counts = 0
    stats = Counter()
    many = Counter()
    for n in (3,4):
        for j in range(256 if n==3 else 12000):
            rows = [c for i,c in enumerate(possible[:8]) if j>>i&1] if n==3 else [
                    c for c in possible if rng.randrange(2)]
            W = [u for u in range(1<<n) if ok(rows,u)]
            if len(W) != 2:
                continue
            found += 1
            diff = difference(W,n)
            for k in (1,2):
                result = all_paths(n,rows,k,diff)
                stats[k,int(0 not in result)] += 1
                many[k,min(3,len(result))] += 1
                counts += sum(result.values())
    print("census",found,"schedules",counts,"hits",sorted(stats.items()),
          "nonempty lanes or no hit", sorted(many.items()), flush=True)
    assert stats[2,1] and stats[1,0] and many[2,3]


def hiding(copies, t, form, g):
    """One of t disjoint XOR triples can change. Its three possible
    supports on a fixed pair of triggers give 01,10,11.
    """
    n = copies*8
    N = n+3*t
    rows = [tuple(v+(8*j if v>0 else -8*j) for v in c)
            for c in unique() for j in range(copies)]
    x = sum(85 << (8*j) for j in range(copies))
    for j in range(t):
        allowed = form if j == g else (1<<(j%3))
        tags = tuple(n+3*j+i for i in (1,2,3))
        rows.extend(parity_gate(tags,0,N))
        for i,tag in enumerate(tags):
            v = (j+i)%n + 1
            target = v if ((x>>(v-1)^allowed>>i)&1)==0 else -v
            rows.extend(ternary((-tag,target),N))
    W = [x, x|(form<<(n+3*g))]
    assert all(ok(rows,z) for z in W)
    return N,rows,W


def trial():
    seen = Counter()
    rng = Random(122)
    sizes = []
    for copies,t in ((1,5),(2,19),(4,61)):
        for g in (0,t//2,t-1):
            signed = rng.randrange(1<<30)
            for form in (3,5,6):
                n,rows,W = hiding(copies,t,form,g)
                cols,F = rename(n,rows,Random(signed))
                words = [relabel(w,cols) for w in W]
                assert all(ok(F,w) for w in words)
                p = prepare(n,F)
                # All four appearances of a scope with one parity of
                # signs are available in the public shortened table.
                triple = Counter(tuple(map(abs,c)) for c in p.clauses if len(c)==3)
                idx = Indexed(p.clauses)
                attempts = ((a*x,b*y) for (a,b,c),r in sorted(triple.items()) if r==4
                            for x,y in product((1,-1),repeat=2)
                            if len(idx.reset((a*x,b*y)) or ()) == 3)
                done = p.batch(idx, attempts)
                assert len(p.steps)==t and done==3*t
                seen[check(p,difference(words,n))] += 1
        sizes.append((n,len(F),t,len(p.live)))
    print("signed hidden",sizes,sorted(seen.items()),flush=True)
    assert sorted(seen.values())==[9,9,9]


def conflict():
    """Residual names need not be unique even on the exact promise."""
    rows = unique()
    for v in range(1,9):
        name = v if (85>>(v-1))&1 else -v
        pad = 1 + v%8
        rows += [(-9,name,pad), (-9,name,-pad)]
    assert [x for x in range(512) if ok(rows,x)] == [85,341]
    survivors=[]
    for pin in (-9,9):
        p = prepare(9,rows,1)
        p.batch(Indexed(p.clauses), [(pin,)])
        assert check(p.finish(), {9}) == (1,)
        survivors.append(len(p.live))
    assert survivors == [8,0]
    print("same merge, differing residuals",survivors)


def large(p, seed):
    rng=Random(seed)
    perm=list(range(1,p.n+1))
    rng.shuffle(perm)
    col=[0]+[v if rng.randrange(2) else -v for v in perm]
    def stream():
        for j,c in enumerate(p.rows()):
            out = tuple(col[t] if t>0 else -col[-t] for t in c)
            yield out[::-1] if j%2 else out
    diff = set(map(abs,col[1:4]))
    plan=prepare(p.n,stream())
    index=Indexed(plan.clauses)
    proposals=list(index.frequent(32))
    compressed=len(plan.clauses)
    done=plan.batch(index,proposals)
    left=len(plan.clauses)
    assert len(plan.steps)==p.r*p.s and done==p.n-3
    assert plan.live==diff
    ans=check(plan.finish(),diff)
    assert ans and not plan.live
    print("large",p.n,compressed,len(proposals),done,left,ans,flush=True)


if __name__ == "__main__":
    exhaustive()
    conflict()
    trial()
    large(Guarded(1,[58*(12+i) for i in range(1,13)]),9721)
    large(Guarded(81,[484,589,704,830]),9722)
