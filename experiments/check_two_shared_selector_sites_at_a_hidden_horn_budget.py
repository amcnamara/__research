"""Paired endpoint roles, actual affine inputs and the split-rank boundary."""
from itertools import product, combinations
from random import Random
from check_signed_selector_search_at_the_hidden_horn_budget import pair, example
from opposite_parity_triggers_on_activated_cubic_lists import (
    links, unconditional, decide as previous, words as prev_words,
)
from coupled_parity_selectors_on_an_activated_cubic_list import (
    decide, lift_loss, public_word, words,
)
from check_horn_deletions_that_change_under_identical_mixed_rows import minimum, close, masks
from check_mixing_the_affine_information_in_a_fixed_polar_map import hidden
from recovering_the_activated_cubic_system_from_one_hidden_map import (
    bits, Span, point, recover, values, multiply,
)
from listing_the_active_triples_on_an_affinely_mixed_binary_map import presentations
from reducing_aliased_coordinates_of_hidden_horn_constraints import (
    decide as earlier,
)
from trying_unit_propagation_before_computing_a_hidden_horn_orientation import attempt
from horn_deletions_on_the_measured_cubic_span import corner_list


def two_trees(h, a, b, c, d, bits):
    return [r for flag, path in enumerate(((a, b, c, d), (c, a, d, b)))
            for u, v in zip(path, path[1:])
            for r in pair(h, flag, u, v, int(bool(u & bits) ^ bool(v & bits)))]


def chain(m, yes):
    h, a, b, c, d = 1, 2, 4, 8, 16
    x, y = 32, 64
    rows = two_trees(h, a, b, c, d, b)
    rows += two_trees(h, x, y, 128, 256, 0)
    for i in range(m):
        rows += pair(x, 0, a, b, 0)
        if i == m-1:
            rows += pair(y, 1, a, b, int(yes))
        else:
            u = 512 << (2*i)
            rows += pair(y, 1, u, 2*u, 0)
            x, y = u, 2*u
    return y.bit_length() if m > 1 else 9, rows

def enlarged(m, yes):
    n, H = chain(m, yes)
    r, F, old = example(m, True)
    def move(w):
        return ((w & 3) << 1) | ((w >> 2) << n)
    def lifted(rows):
        return [(move(s), move(f ^ (s & 2))) for s, f in rows]
    return n+r-2, H+lifted(F), H+lifted(old)

def reciprocal(m):
    H = []
    for j in range(m):
        a, b, c, d = [1 << (4*j+i) for i in range(4)]
        for gate, u, v in ((a,c,d), (b,c,d), (c,a,b), (d,a,b)):
            H += pair(gate, 1, u, v, 0)
    return H



def obstruction(m):
    a,b=1,2
    F,H=[],[]
    for j in range(m):
        x,y,u,v=[4<<(4*j+i) for i in range(4)]
        L=(pair(x,1,a,b,1)+pair(y,0,a,b,0)+pair(a,1,x,y,0)+pair(b,1,x,y,0)
           +pair(u,1,a,b,1)+pair(v,0,a,b,1)+pair(a,1,u,v,0)+pair(b,1,u,v,0)
           +pair(u,1,x,y,0)+pair(v,1,x,y,0)+pair(y,1,u,v,0)+pair(x,0,u,v,1))
        F+=L[:-2]+L[-1:]
        H+=L
    return 4*m+2,F,H

def lost_parities():
    for m in (1, 2, 3, 7):
        n, F, H = obstruction(m)
        sys = links(n, H)
        assert close(n, F)[0] == set(H)
        assert all((mask & ~3 & ~v).bit_count() <= 1 for mask, v in F)
        assert lift_loss(n, sys) == m and not unconditional(sys).basis
        assert not any(Span(arm).residue(1) == 0 for arms in sys.values() for arm in arms)
        assert decide(n, H, 2) == ("OPEN", None)
        if m <= 3:
            assert decide(n, H, 2*m) == ("OPEN", None)
            assert decide(n, H, 2*m+1)[0] == "YES"
            sol = [w for w in range(1<<n) if all(w&t != p for t, p in H)]
            assert len(sol) == 1 + (1 << (m+1))
            assert all({w>>i&1 for w in sol} == {0,1} for i in range(n))
            if m <= 2:
                assert minimum(n,F)[0] == 2
        signed = [multiply(n, (sel << 1) | (1-flag), f)
                  for sel, arms in sys.items()
                  for flag, arm in enumerate(arms) for f in arm]
        mixed = Span(signed)
        for j in range(m):
            x, y, u, v = [4 << (4*j+i) for i in range(4)]
            assert not mixed.residue((x|3)<<1)
            assert not mixed.residue(((u|v|3)<<1)|1)
        print("anonymous split loss", m, n, len(F), len(H), attempt(n,H,0)[0])


def controls():
    specs = [(1, 0, 0, 4, 1), (1, 0, 0, 2, 1), (0, 0, 2, 4, 1),
             (1, 1, 3, 4, 0), (1, 1, 2, 4, 0), (3, 1, 2, 4, 1), (3, 0, 0, 4, 0)]
    for alt in (False, True):
        H = [r for j, (t,f,a,b,p) in enumerate(specs)
             for r in pair(1<<t, f, 1<<a, 1<<b, p ^ (j==2 and alt))]
        assert close(5,H)[0] == set(H)
        assert previous(5,H,5)[0] == "OPEN"
        sy = links(5,H)
        assert not lift_loss(5,sy) and minimum(5,H)[0] == 3
        if not alt:
            assert all(not values(sy[i][int(bool(i&2))], 2*2+1) for i in sy) is False
            assert all(not values(sy[i][int(bool(i&3))], 2*2+1) for i in sy)
            assert unconditional(sy).basis == [40]
            for delta, sx in product(range(2), repeat=2):
                for w in range(32):
                    if ((w^(w>>3))&1) == delta:
                        gates = sx | ((sx ^ delta)<<3) | (w&2)
                        assert any(values(sy[i][int(bool(i & gates))], 2*w+1) for i in sy)
        log = {}
        ans,w = decide(5,H,2,log)
        print("five",alt,ans,w,log)
        assert ans == ("YES" if alt else "NO")
        N, rows, _ = hidden(5,masks(5,H),461)
        log = []
        verdict,out = public_word(N,rows,3,log)
        assert verdict == ans and (not alt or not values(rows,point(N,out)))
        print("five public",N,len(rows),verdict,log)
    for m in (1,2,6,10):
        H = reciprocal(m)
        assert close(4*m,H)[0] == set(H)
        assert lift_loss(4*m,links(4*m,H)) == m
        assert decide(4*m,H,0) == ("YES",0)
        print("reciprocal",4*m,m)


def large():
    for m in (1, 2, 4, 9, 16):
        for yes in (False, True):
            n, F,H = enlarged(m,yes)
            center = sum(1 << (n-3*m+3*i+1) for i in range(m))
            assert all((mask & ~7 & ~(v ^ center)).bit_count() <= 1 for mask,v in F)
            if m <= 9:
                assert close(n,F)[0] == set(H)
            sys = links(n,H)
            assert not lift_loss(n,sys)
            assert previous(n,H,n)[0] == earlier(n,H,3)[0] == "OPEN"
            log = {}
            ans,w = decide(n,H,0,log)
            assert ans == ("YES" if yes else "NO")
            assert log["steps"] == log["pairs"] == m
            print("chain",m,n,len(H),len(F),ans,log)

def random_trials():
    random = Random(4038)
    counts = [0]*5
    for n in (5, 6, 7, 8):
        for _ in range(150):
            gates = range(1+random.randrange(2, n-1))
            choices = {}
            # At most two selectors in each original endpoint block.
            part = {i: i//2 if i in gates else random.randrange((len(gates)+1)//2)
                    for i in range(n)}
            for i in gates:
                for a, b in combinations(range(n), 2):
                    if i in (a,b) or part[a] != part[b] or random.random() < .25:
                        continue
                    edges = pair(1<<i, random.randrange(2), 1<<a, 1<<b, random.randrange(2))
                    choices[edges[0][0]] = edges
            H = [r for family in choices.values() for r in family]
            if close(n,H)[0] != set(H):
                continue
            F = list(H)
            random.shuffle(F)
            for j in reversed(range(len(F))):
                G = F[:j]+F[j+1:]
                if close(n,G)[0] == set(H):
                    F = G
            k = minimum(n,F)[0]
            h = lift_loss(n,links(n,H))
            valid = [w for w in range(1<<n) if all(w&m != v for m,v in H)]
            for cap in (0,k,k+3*h):
                log = {}
                ans, w = decide(n,H,cap,log)
                if ans == 'OPEN':
                    assert cap < k+3*h
                    counts[4] += cap==k
                else:
                    assert (w in valid and ans == 'YES') if valid else ans == 'NO'
            counts[0] += 1
            counts[1] += bool(valid)
            counts[2] += h>0
            counts[3] += log.get('pairs',0)>0
    print("small systems, feasible, split dependencies, shared pairs, missed at k",counts)

def mixed(yes, offset=0):
    n,H=chain(1,yes)
    order = [2,3,4,5,6,0,1,7,8]
    def p(w):
        return sum(1<<order[i] for i in bits(w))
    F=[(p(m),p(v)^ (p(m)&offset)) for m,v in H]
    N, rows, names=hidden(n, masks(n,F), 7123)
    chart = recover(N,rows)
    reads = list(presentations(chart))
    old=[earlier(n,corner_list(r),3)[0] for r in reads]
    plain=[attempt(n,corner_list(r),0)[0] for r in reads]
    trace=[]
    ans, w=words(reads,0,trace)
    print('public',yes,offset,N,len(rows),prev_words(reads,3)[0],old,plain,ans,trace)
    assert ans == ('YES' if yes else 'NO')
    assert prev_words(reads,3)[0] == "OPEN"
    if ans=='YES':
        assert not values(rows,point(N,w))
        print('old',values(names[3:3+n], 2*w+1))

if __name__ == "__main__":
    controls()
    lost_parities()
    random_trials()
    large()
    mixed(False)
    mixed(True)
