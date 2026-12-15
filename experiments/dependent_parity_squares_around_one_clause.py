"""An original witness can still encode 3-SAT after every singleton trial.

Old sites are one-bit masks. A source literal is (index, false value).
No true source positions, translations or order are sent to read_paths.
"""
from collections import Counter
from itertools import product
from random import Random

import affine_projections_before_selecting_hidden_parity_defaults as raw
import safe_substitutions_before_guessing_hidden_parity_sites as safe
from blocking_the_one_sided_arms_of_a_mixed_selector_map import constant_section
from check_hidden_parity_defaults_without_the_rank_loss import elim, gate_polys
from check_horn_deletions_that_change_under_identical_mixed_rows import close
from check_signed_selector_search_at_the_hidden_horn_budget import pair
from recovering_the_activated_cubic_system_from_one_hidden_map import restrict
from trying_unit_propagation_before_computing_a_hidden_horn_orientation import attempt


def lifted(r, cnf, offset=2, *, share=True):
    B = ((1 << r)-1) << offset
    n = offset + (3*r if share else r)
    H = []
    for clause in cnf:
        assert len(clause) == len(set(i for i,b in clause)) == 3
        u,v,w = 1<<n, 2<<n, 4<<n
        B |= w
        for j,(i,b) in enumerate(clause):
            assert 0 <= i < r and b in (0,1)
            h = 1<<(i+offset)
            x = 1<<(offset+(b+1)*r+i if share else n+3+j)
            y,a,p = [(u,w,0),(v,w,1),(u,v,0)][j]
            for law in [(x,1,y,a,p),(h,b,y,a,p),(y,1,x,h,1-b),(a,1-p,x,h,1-b)]:
                H.extend(pair(*law))
        n += 3 if share else 6
    assert all((s & ~B & ~v).bit_count() <= 1 for s,v in H)
    assert len(H) == 2*len({m for m,_ in H})
    return n,H,B


def read_paths(n,H):
    """Exhaust path middles. Reject only by their own triggered equations."""
    S = raw.links(n,H)
    if S is None:
        return "OPEN", None, 0
    edges = {p >> 1 for ab in S.values() for arm in ab for p in arm}
    middles,paths = [],0
    for c in raw.parts(S):
        internal = [e for e in edges if c & e]
        if c.bit_count() == 3 and len(internal) == 2:
            middles.append(internal[0] & internal[1])
            paths |= c
    ties = [p for ab in S.values() for arm in ab for p in arm if p >> 1 & paths]
    count = 0
    open_case = False
    for setting in product((0,1),repeat=len(middles)):
        count += 1
        eq = []
        for h,b in zip(middles,setting):
            eq.append(2*h+b)
            eq.extend(S.get(h, ([],[]))[b])
        if raw.solve(n,eq) is None:
            continue
        w = raw.solve(n,eq+ties)
        if w is not None and all(w & m != a for m,a in H):
            return "YES",w,count
        open_case = True
    return ("OPEN" if open_case else "NO"),None,count


def verify_pins(n,H):
    """Compare all ElimLin stages to direct restriction by each triggered arm."""
    S = raw.links(n,H)
    gates = gate_polys(n,H)
    R = len(raw.Span(gates).basis)
    assert len(gates)*3 == R*4 and not raw.unsplit(n,S).basis
    logs = Counter()
    for j in range(n):
        i = 1<<j
        together = []
        for b in [0,1]:
            arm = S.get(i, ([],[]))[b]
            rows = [raw.multiply(n,2*t+1-c,p) for t,ab in S.items()
                    for c,side in enumerate(ab) if (t,c)!=(i,b) for p in side]
            assert len(raw.Span(rows).basis)==R
            pin = 2*i+b
            out,stages,rank = elim(n,gates+[pin])
            L = raw.Span(arm).basis
            assert out=="OPEN" and stages==([1,len(L)] if L else [1])
            # Substitute the claimed linear equations directly and check
            # both linear and quadratic ranks on the remaining columns.
            rows = gates
            for f in sorted(raw.Span([pin]+L).basis, key=int.bit_length,reverse=True):
                rows = [restrict(n,t,f>>1,f.bit_length()-2,f&1) for t in rows]
            assert len(raw.Span(rows).basis)==len(raw.Span(t>>(n+1) for t in rows).basis)==rank
            together.extend([pin]+L)
            logs[len(L)] += 1
        # Zero intersection of the two spaces of vanishing affine forms.
        assert not raw.Span(together).null
    return logs


def sample(k):
    return [[(i,(m>>i)&1) for i in range(3)] for m in range(k)]


def compare():
    for share in [False,True]:
        for k in [7,8]:
            n,H,B = lifted(3,sample(k),0,share=share)
            assert close(n,H)[0] == set(H)
            S = raw.links(n,H)
            assert all((c&B).bit_count()==1 for c in raw.parts(S))
            assert constant_section(n,H) is None and attempt(n,H,0)[0]=="OPEN"
            log = {}
            t = safe.plan(n,H,B.bit_count(),log)
            assert t and not log["required"] and log["fixed"]==0
            if share:
                assert set(log["ranks"]) == {3} and len(t.basis)==n
            singleton = verify_pins(n,H)
            print("shared",share,k,n,len(H),log["width"],singleton)
            if share:
                ans,w,cases = read_paths(n,H)
                assert ans==("NO" if k==8 else "YES")
                assert w is None or w & 7 == 7
                print("original verdict",ans,w,cases)

    rng = Random(924786)
    total = Counter()
    for r in range(3,8):
        for _ in range(40):
            # Force both signs at every variable, retain proper scopes.
            C = [[(i,b) for i in rng.sample(range(r),3)] for b in [0,1]]
            C += [[(i,rng.randrange(2)) for i in rng.sample(range(r),3)]
                  for j in range(rng.randrange(r,7*r))]
            for i in range(r):
                for b in (0,1):
                    if not any((i,b) in c for c in C):
                        C.append([(i,b),((i+1)%r,0),((i+2)%r,1)])
            true = {w for w in range(1<<r) if all(
                any(w >> i & 1 != b for i,b in c) for c in C)}
            n,H,B = lifted(r,C)
            permutation = rng.sample(range(n),n)
            flip = rng.getrandbits(n)
            def shift(w):
                return sum(1 << permutation[i] for i in raw.bits(w))
            measured = [(shift(m),shift(a^(m&flip))) for m,a in H]
            rng.shuffle(measured)
            ans,w,cases = read_paths(n,measured)
            assert ans==("YES" if true else "NO")
            assert cases<=1<<r
            if w is not None:
                old = sum((w >> pi & 1) << i for i,pi in enumerate(permutation)) ^ flip
                assert old >> 2 & ((1<<r)-1) in true
            total[ans] += 1
    print("translated",total)


if __name__ == "__main__":
    compare()
