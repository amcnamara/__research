"""Check a bad first split, conjunction of independent probes and the public alternative."""
from unittest.mock import patch
from hashlib import sha256
import trying_unit_propagation_before_computing_a_hidden_horn_orientation as baseline
from collections import Counter
from itertools import combinations
from random import Random

import affine_projections_before_selecting_hidden_parity_defaults as raw
import charged_components_from_public_cross_dependencies as first
import safe_substitutions_before_guessing_hidden_parity_sites as safe
from check_a_third_pinned_selector_on_public_quadratic_rows import valid
from check_horn_deletions_that_change_under_identical_mixed_rows import close, masks, minimum
from check_mixing_the_affine_information_in_a_fixed_polar_map import hidden
from check_hidden_parity_defaults_without_the_rank_loss import earlier, elim, gate_polys
from check_signed_selector_search_at_the_hidden_horn_budget import pair
from trying_unit_propagation_before_computing_a_hidden_horn_orientation import attempt


def test_unavoidable(n, system):
    """Directly erase each arm rather than projecting a nullspace."""
    full = [(i, b, raw.multiply(n, 2*i+1-b, f))
            for i, arms in system.items() for b, arm in enumerate(arms) for f in arm]
    rank = len(raw.Span(f for _, _, f in full).basis)
    compulsory = sum(i for i in system if all(
        len(raw.Span(f for j, a, f in full if (i, b) != (j, a)).basis) < rank
        for b in (0, 1)))
    assert compulsory == safe.unavoidable(n, system)
    return compulsory


def stress(seed=87439):
    rng = Random(seed)
    stat = Counter()
    for n in range(4, 10):
        for _ in range(240):
            k = rng.randrange(1, min(n-1, 5))
            wild = rng.sample(range(n), k)
            B = sum(1 << j for j in wild)
            block = [rng.randrange(k+2) for j in range(n)]
            for j, d in enumerate(wild):
                block[d] = j
            z = rng.getrandbits(n)
            choices = []
            for i in range(n):
                for j, h in combinations(range(n), 2):
                    if block[j] != block[h] or i in (j,h):
                        continue
                    for b in range(2):
                        for p in range(2):
                            rows = pair(1<<i, b, 1<<j, 1<<h, p)
                            allowed = [(m,v) for m,v in rows if
                                       (m & ~B & ~(z ^ v)).bit_count() <= 1]
                            if allowed:
                                choices.append((rows,allowed))
            rng.shuffle(choices)
            selected = {}
            for rows, allowed in choices:
                if len(allowed) == 2 and rng.random() < .55:
                    selected[rows[0][0]] = rows
            F = [item for rows in selected.values() for item in rows]
            system = raw.links(n,F)
            Q = raw.Span(raw.multiply(n,2*i+1-b,f)
                         for i,arms in system.items() for b,arm in enumerate(arms)
                         for f in arm)
            for rows, allowed in choices:
                m = rows[0][0]
                if len(allowed) == 1 and m not in selected:
                    trial = raw.links(n,rows)
                    ((i,arms),) = trial.items()
                    b = int(bool(arms[1]))
                    if not Q.residue(raw.multiply(n,2*i+1-b,arms[b][0])):
                        selected[m] = rows
                        F.extend(allowed)
            H = [item for rows in selected.values() for item in rows]
            if close(n,F)[0] != set(H):
                continue
            rng.shuffle(H)
            system = raw.links(n,H)
            assert not test_unavoidable(n,system) & ~B
            assert all((c&B).bit_count() <= 1 for c in raw.parts(system))
            tr = {}
            ans,w = safe.decide(n,H,k,tr)
            sols = valid(n,F)
            assert (ans == "YES" and w in sols) if sols else ans == "NO"
            stat[ans] += 1
            if "pending" in tr:
                assert all(c&B for c in tr["pending"])
                stat["fixed"] += tr["fixed"]
                stat["pending"] += len(tr["pending"])
                stat["marked"] += sum(bool(c & tr["required"]) for c in tr["pending"])
            stat["extras"] += len(H)-len(F)
    print("small",stat)


def measured(W, deleted):
    """A row (selector,sign,u,v,d) means the arm forces u xor v = d."""
    F, H = [], []
    for i, b, u, v, c in W:
        for m, w in pair(i,b,u,v,c):
            H.append((m,w))
            if (m & ~w & ~deleted).bit_count() <= 1:
                F.append((m,w))
    assert len(H) == 2*len({m for m,_ in H})
    return F,H


LOCAL = [
    (64, 0, 8, 32, 1), (2, 0, 8, 128, 0), (2, 1, 1, 4, 0),
    (1, 1, 4, 32, 0), (2, 0, 4, 64, 0), (1, 1, 16, 32, 0),
    (16, 1, 1, 128, 1), (8, 1, 16, 64, 0), (1, 0, 64, 128, 0),
    (16, 1, 8, 128, 0), (1, 0, 4, 128, 0), (64, 1, 1, 32, 0),
    (2, 1, 1, 8, 1), (2, 1, 16, 32, 0), (2, 0, 1, 128, 0),
    (2, 0, 32, 64, 0), (2, 0, 1, 16, 1), (64, 1, 8, 128, 0),
]
SIX = [
    (32, 0, 4, 16, 1), (2, 1, 1, 4, 0), (32, 1, 4, 8, 0),
    (2, 0, 1, 16, 0), (8, 1, 1, 32, 1), (8, 1, 1, 16, 0),
    (16, 1, 8, 32, 0), (2, 0, 1, 8, 1), (2, 1, 8, 16, 0),
    (2, 1, 1, 32, 1), (2, 0, 4, 32, 0),
]
EIGHT = [
    (16, 0, 32, 64, 1), (4, 0, 1, 8, 0), (16, 1, 1, 128, 0),
    (1, 0, 2, 16, 0), (2, 1, 8, 64, 0), (64, 1, 2, 16, 1),
    (4, 1, 1, 128, 0), (2, 0, 1, 32, 1), (32, 1, 2, 16, 0),
    (4, 0, 8, 128, 0), (2, 1, 8, 128, 0), (128, 1, 2, 16, 1),
    (16, 1, 8, 32, 0),
]


def projections(n, E, B):
    return {w & B for w in range(1<<n) if all(
        ((2*w+1)&p).bit_count()%2 == 0 for p in E.basis)}


def controls():
    for W,n,B,wanted in [(SIX,6,3,[(2,2),(2,0),(2,0)]),
                         (EIGHT,8,7,[(3,3)]*3), (LOCAL,8,3,[(2,2),(2,-1),(2,0)])]:
        F,H = measured(W,B)
        assert close(n,F)[0] == set(H) and len(F)+1 == len(H)
        system = raw.links(n,H)
        blocks = raw.parts(system)
        assert all((C & B).bit_count() <= 1 for C in blocks)
        labels = {1<<j:C for C in blocks for j in raw.bits(C)}
        A = raw.unsplit(n,system)
        E,prices = raw.propagate(system,labels,A)
        assert projections(n,E,B) == set(range(B+1))
        S,_,_ = first.propose(system,blocks,first.crossings(system,labels),E,prices)
        ranks = []
        for f in S:
            sizes = []
            for s in [0,1]:
                L,_ = raw.propagate(system,labels,raw.include(E,[f^s]))
                sizes.append(len(projections(n,L,B)).bit_length()-1 if L else -1)
            ranks.append(tuple(sizes))
        assert ranks == wanted
        impossible = test_unavoidable(n,system)
        answers = valid(n,F)
        report = {}
        verdict,word = safe.decide(n,H,B.bit_count(),report)
        assert verdict == "YES" and word in answers
        print("control",n,B,len(H),answers,A.basis,S,ranks,impossible,report["ranks"])
        if W is SIX:
            assert answers == [7,17,34,44]
            assert all(minimum(n,L)[0] == t for L,t in [(F,2),(H,3)])
            assert earlier(n,H,2)[0] == elim(n,gate_polys(n,H))[0] == "OPEN"
            assert attempt(n,H,0) == ("YES",44)
        if W is EIGHT:
            assert impossible == 0 and report["fixed"] == 1 and sum(report["ranks"]) == 5
    assert W is LOCAL and answers == [10,55,119,137]
    assert E.basis == [22,111] and set(H)-set(F) == {(104,0)}
    Q = raw.Span(raw.multiply(n,2*i+1-b,2*(u|v)+s)
                 for i,b,u,v,s in LOCAL)
    assert len(Q.basis)==17 and Q.null==[(1<<17)-1]
    assert all(Q.residue((j & 7) ^ (raw.multiply(n,2,4) if j & 8 else 0))
               for j in range(1,16))
    table = []
    for s in [0,1]:
        L,_ = raw.propagate(system,labels,raw.include(E,[128|s]))
        table.append([[sorted(projections(n,raw.include(L,arm+[2*i|b]),3))
                       for b, arm in enumerate(system[i])] for i in [1,2]])
    assert table == [[[[0,2],[1,3]],[[1],[2,3]]],[[[2],[3]],[[1],[2,3]]]]
    print("projecting the two split children",table)


def growing(m,yes,flip):
    """Two unused positions, m early endpoint pairs, m copies, then eight triangles."""
    a,b,c = 1<<(2+8*m),1<<(3+8*m),1<<(4+8*m)
    B = a|b|c
    F0 = []
    toggle = 0
    for j in range(m):
        start = 2+2*m+6*j
        i = 1<<(start+4)
        u = 1<<(2+2*j)
        F0.append((i,1,u,2*u,0))
        toggle |= i
        def tag(t):
            return a if t==1 else b if t==2 else t<<(start-2)
        F0.extend((tag(r),s,tag(y),tag(z),p) for r,s,y,z,p in LOCAL)
    for j in range(8):
        u = 1<<(5+8*m+2*j)
        F0.extend([(a,j&1,u,2*u,0),(b,(j>>1)&1,2*u,a,0),
                   (c,j>>2,u,a,0 if yes and j==5 else 1)])
    F,H = measured(F0,B)
    if flip:
        def swap(R):
            return [(u,v^(u&toggle)) for u,v in R]
        F,H = swap(F),swap(H)
    n = 21+8*m
    # presentations scans triples in itertools.combinations order.
    H.sort(key=lambda row: tuple(raw.bits(row[0])))
    return n,B,F,H


def scale():
    for m in (1,2,3,5,8):
        for yes in [False,True]:
            n,B,F,H = growing(m,yes,True)
            if m <= 3:
                assert close(n,F)[0] == set(H)
            assert len(H) == 38*m+48 and len(F) == 37*m+48
            system = raw.links(n,H)
            assert all((C&B).bit_count()<=1 for C in raw.parts(system))
            assert safe.unavoidable(n,system)==B
            fast,slow = {},{}
            ans,w = safe.decide(n,H,3,fast,cap=3)
            assert ans == ("YES" if yes else "NO")
            if yes:
                assert w & B == (B ^ (1<<(3+8*m)))
                assert all(w & u != v for u,v in F)
            prior,_ = first.decide(n,H,3,slow)
            assert prior == ans
            assert earlier(n,H,3)[0] == attempt(n,H,0)[0] == "OPEN"
            assert elim(n,gate_polys(n,H))[0] == "OPEN"
            seen = []
            def count(iterable,length):
                for indices in combinations(iterable,length):
                    seen.append(indices)
                    yield indices
            with patch.object(baseline,"combinations",count):
                xp,xw = attempt(n,H,3)
            assert xp == ans
            if yes:
                assert all(xw & mask != v for mask,v in F)
            assert slow["width"] == 3*m+1
            assert slow["nodes"] == (4<<m)+int(not yes)
            assert fast["cases"] == (6 if yes else 8)
            print("scale",m,n,ans,slow["nodes"],slow["depth"],fast["ranks"],
                  fast["cases"],"subset",len(seen),seen[-1])
            assert slow["nodes"] >= 1<<m and slow["depth"] >= m
            assert fast["ranks"] == [1,1,1] and fast["fixed"] == 2*m




def physical(yes, seed=82279):
    """Read the actual public equations. Retain hidden names for the final audit."""

    W = LOCAL + [(1,1,4,8,0),(8,1,1,128,int(not yes))]
    n = 8
    F,H = measured(W,3)
    assert len(F)==39 and close(n,F)[0] == set(H)
    assert valid(n,F) == ([10] if yes else [])
    N, rows, names = hidden(n, masks(n,F), seed)
    old = None
    digest = sha256()
    for r in rows:
        digest.update(r.to_bytes((N*N+N+8)//8,"little"))
    assert (N,len(rows)) == (543,626)
    assert digest.hexdigest() == (
        "a4a4ea2893c06a10ac19a78d0cd234dcea0cfa546a925c1ff87f02f6a8c4d4ac" if yes else
        "a52e3b6c4e980e7628860339d21dad15eeede4e2f25a27ea6b018ecd8f20a488")
    print("physical",yes,seed,N,len(rows),digest.hexdigest())
    charts = []
    def capture(a,r):
        charts.append(raw.recover(a,r))
        return charts[-1]
    history = []
    with patch.object(safe,"recover",capture):
        answer,w = safe.public_word(N,rows,2,history,cap=2)
    assert answer == ("YES" if yes else "NO")
    if w is not None:
        assert not raw.values(rows,raw.point(N,w))
        old = raw.values(names[3:11],2*w+1)
        assert old==10
    (verdict,tr), = history
    assert old == (10 if yes else None)
    assert verdict == answer and tr["required"] == 3 and tr["ranks"] == [1,1]
    assert tr["cases"] == (2 if yes else 4)
    print("returned",old,history)
    baseline = []
    for x in raw.presentations(charts[0]):
        G = raw.corner_list(x)
        system = raw.links(n,G)
        if system:
            test_unavoidable(n,system)
        baseline.append((first.decide(n,G,2)[0],earlier(n,G,2)[0],
                         attempt(n,G,0)[0],attempt(n,G,2)[0],
                         elim(n,gate_polys(n,G))[0] if system else "-"))
    assert elim(N,rows) == ("OPEN",[],626)
    assert len(baseline)==2 and all(
        z[0]==z[3]==z[4]==answer and z[1]=="OPEN" for z in baseline)
    assert [z[2] for z in baseline] == ["OPEN","YES" if yes else "OPEN"]
    print("comparison",baseline)



def missed():
    extra = [1,2,4,8] + [raw.multiply(8,2<<i,2<<j) for i,j in combinations(range(3),2)]
    Q = [raw.multiply(8,2*i+1-b,2*(u|v)+s) for i,b,u,v,s in EIGHT]
    assert len(raw.Span(Q).basis) == 12 and len(raw.Span(Q+extra).basis) == 19
    for m in (1,2,4,9,17):
        rows = []
        for t in range(m):
            def label(a):
                return a if a < 8 else a << (5*t)
            rows.extend((label(i),b,label(u),label(v),s) for i,b,u,v,s in EIGHT)
        n = 3 + 5*m
        F,H = measured(rows,7)
        if m <= 4:
            assert close(n,F)[0] == set(H)
        trial = safe.plan(n,H,3)
        assert len(trial.basis) == 3*m+2 and trial.finish(3) == ("OPEN",None)
        assert trial.report["fixed"] == 1 and trial.report["required"] == 0
        assert trial.report["ranks"] == [2*m+1,m+1]
        assert attempt(n,H,0)[0] == first.decide(n,H,3)[0] == "YES"
        print("missed",m,n,trial.report["ranks"])


if __name__ == "__main__":
    controls()
    missed()
    stress()
    scale()
    for bit in (True,False):
        physical(bit)
