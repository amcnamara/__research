"""Test the complete measured lists and the received physical equations."""
from collections import Counter
from hashlib import sha256
from itertools import product
from random import Random
from struct import pack

from six_trigger_contacts_with_one_shared_passive_site import phases,pair,printed
from check_binary_phases_and_shared_passive_inputs import mixed_examples,closure
from dependent_parity_squares_around_one_clause import raw,safe,close
from compatible_selector_arms_on_hidden_cubic_maps import Omission
from reading_triangle_components_before_a_physical_pin import emit,observe,value
from contract_private_parity_endpoints_before_phase_selection import decide,public


def direction(c,d,l,r,z=0,t=0,flip=0):
    x,y = c,2*c
    a,b = d,2*d
    if not z:
        return [(x,1,a,b,r),(y,1-l,a,b,r)]
    out = []
    for i,high,p in ((x,1,t),(y,1-l,t^flip)):
        out.extend([(i,high,a,z,p),(i,1-high,b,z,p^r)])
    return out


def contact(c,d,l,r,z=0,s=0,t=0,u=0,flip=0):
    return direction(c,d,l,r,z,t,flip)+direction(d,c,r,l,s,u,flip)


def lifted(t,good,offset=2):
    # Two directed circuits of implications sharing position zero.
    names = [1<<(offset+2*i) for i in range(2*t-1)]
    arcs = []
    for j in range(2):
        sites = names[j*(t-1)+1:(j+1)*(t-1)+1]
        arcs.extend([(names[0],sites[0],j,1),
                     (sites[-1],names[0],0,j*int(not good))])
        arcs.extend((c,d,0,1) for c,d in zip(sites,sites[1:]))
    n = offset+2*len(names)
    z = [1<<(n+j) for j in range(len(arcs))]
    return printed(n+len(arcs),[contact(*a,w) for a,w in zip(arcs,z)],2*sum(names))


def sole(join=True,odd=True,offset=2):
    P = [1<<(offset+2*j) for j in range(3)]
    D = [1<<(offset+6+3*j) for j in range(3)]
    n = offset+15
    contacts = []
    B = 2*sum(P)+4*sum(D)
    for j,d in enumerate(D):
        t = int(odd or j!=2)
        contacts.extend([contact(P[j-1],d,0,0,4*d),
                         contact(P[j],d,0,0,4*d if join else 1<<(n+j),t=t)])
    if join:
        return printed(n,contacts,B)
    # After making the sites private, translate each newly separated
    # offset-one endpoint back to the same low sign as its parity neighbour.
    B = 2*sum(P+D)
    z = (7 if odd else 3)<<n
    H = [row for law in contacts for gate in law for row in pair(*gate)]
    F = [(s,v) for s,v in H if (s & ~(v^z) & ~B).bit_count()<=1]
    assert len(F)==66
    return n+3,H,F,B


def basic(n,H,F,B):
    obj = Omission(n,H)
    S = obj.system
    assert not raw.unsplit(n,S).basis
    assert all(obj.independent([g]) for g in obj.groups)
    assert all((c&sum(S)).bit_count()==2 for c in raw.parts(S))
    assert closure(n,F)==(set(H),obj.rank)
    if n<=22:
        assert close(n,F)[0]==set(H)
    return obj.rank


def read(N,rows):
    obs = observe(N,rows)
    n = len(obs.variables)
    H = close(n,obs.H)[0]
    log,prior = {},{}
    ans,w = decide(n,H,log)
    assert phases(n,H)[0]=="OPEN"
    old,y = safe.decide(n,H,len(raw.parts(raw.links(n,H))),prior)
    if ans=="OPEN":
        assert not log
        w = y
    else:
        assert old==ans
    word = None if w is None else obs.lift(w)
    if word:
        assert not any(value(N,word,row) for row in rows)
    return ans,word,log,prior["cases"],old


def received():
    # Include each of the actual sparse files of the six-product ring.
    old = list(mixed_examples())[2:]
    for j in range(2):
        a,h,f,b = old[j][1]
        n,H,F,B = sole(True,not j)
        assert (a,set(h),set(f),b)==(n,set(H),set(F),B)
    for case,wanted in [(lifted(3,False),"NO"),(lifted(3,True),"YES"),
                        (sole(),"NO"),(sole(False),"YES"),
                        (sole(True,False),"YES"),(sole(False,False),"YES")]:
        n,H,F,B = case
        rank = basic(*case)
        assert rank==30 and B.bit_count()==len(raw.parts(raw.links(n,H)))
        N,rows,labels,_ = emit(n,F,2,19866)
        h = sha256()
        for row in rows:
            h.update(pack("<I"+"Q"*len(row),len(row),*row))
        ans,x,log,cases,old_ans = read(N,rows)
        assert old_ans==wanted and ans==("OPEN" if n==17 else wanted)
        assert bool(x)==(wanted=="YES")
        if x:
            o = sum(x[j]<<k for k,j in enumerate(labels))
            assert all(o&m!=a for m,a in H)
        print("received",n,len(H),len(F),B.bit_count(),N,len(rows),h.hexdigest(),
              ans,cases,old_ans,log,sha256(x[1:]).hexdigest() if x else "-")


def sharing():
    hits = []
    for shared in (True,False):
        for r,t in product(range(2),repeat=2):
            blocks = [contact(1,16,0,r,64),contact(4,16,0,r,64 if shared else 128,t=t)]
            H = [row for block in blocks for gate in block for row in pair(*gate)]
            n = 7 if shared else 8
            basic(n,H,H,0)
            count = len({w&63 for w in range(1<<n) if all(w&m!=v for m,v in H)})
            assert count==((4 if t else 24) if shared else 28)
            hits.append(count)
    print("splitting",hits)


def translation():
    rng = Random(2317)
    results = Counter()
    for good in (True,False):
        n,H,F,_ = lifted(3,good)
        for _ in range(80):
            perm = rng.sample(range(n),n)
            z = rng.getrandbits(n)
            def remap(w):
                return sum(1<<perm[j] for j in raw.bits(w))
            F1 = [(remap(m),remap(v^(z&m))) for m,v in F]
            H1 = [(remap(m),remap(v^(z&m))) for m,v in H]
            assert closure(n,F1)[0]==set(H1)
            rng.shuffle(H1)
            ans,w = decide(n,H1)
            assert ans==("YES" if good else "NO")
            if good:
                u = sum((w>>p&1)<<j for j,p in enumerate(perm))^z
                assert all(u&m!=v for m,v in H)
            results[ans] += 1
    print("translations",results)


def classify():
    # Exhaust all signed laws on the four topologies forced by the arm test.
    total = Counter()
    for z,s in product((0,16),(0,32)):
        x,y = 1,4
        pattern = contact(x,y,0,0,z,s)
        # For a double the two triggers at a given selector must be opposite.
        count = len(pattern)
        for th in range(16):
            for edge in range(1<<count):
                rows = []
                for j,(i,b,h,k,e) in enumerate(pattern):
                    rows.extend(pair(i,b^int(bool(i&th)),h,k,edge>>j&1))
                S = raw.links(6,rows)
                if raw.unsplit(6,S).basis:
                    continue
                answer,w = decide(6,rows)
                sol = {v&15 for v in range(64) if all(v&m!=b for m,b in rows)}
                assert answer=="YES" and w&15 in sol
                assert closure(6,rows)==(set(rows),count-1)
                total[(count,len(sol))] += 1
                # Condition on each active word. Erase the two passive sites
                # by direct projection to four active sites as an independent check.
                for i in range(16):
                    c = (i^th) & 3
                    d = ((i^th)>>2)&3
                    wrong_c = c in (1,2)
                    wrong_d = d in (1,2)
                    legal = not ((not z and wrong_d and c) or (not s and wrong_c and d))
                    if z or s:
                        trigger = 0 if z else 2
                        twist = ((edge>>trigger) ^ (edge>>(trigger+2)))&1
                        legal &= (wrong_c and wrong_d)==bool(twist)
                    assert (i in sol)==legal
    assert total == {(4,8):16,(6,10):64,(8,12):64,(8,4):64}
    print("signed patterns",total)


def wide():
    for k in [2,8,64]:
        for good in (False,True):
            n,H,F,B = lifted(3,good)
            for j in range(k):
                c = 1<<n
                z = 4*c
                old = n
                n,H1,F1,B1 = printed(old+3,[contact(c,4,j%2,(j//2)%2,z)],2*c+8)
                H += H1
                F += F1
                B |= B1
            rank = basic(n,H,F,B)
            assert B.bit_count()==k+5
            assert max(c.bit_count() for c in raw.parts(raw.links(n,H)))==k+4
            log = {}
            out,w = decide(n,H,log)
            assert out==("YES" if good else "NO")
            if w is not None:
                assert all(w&m!=v for m,v in F)
            print("wide",n,len(H),rank,B.bit_count(),out,log)


def dense():
    from check_mixing_the_affine_information_in_a_fixed_polar_map import hidden
    from check_horn_deletions_that_change_under_identical_mixed_rows import masks
    n,H,F,B = printed(7,[contact(4,16,1,0,64)],40)
    assert basic(n,H,F,B)==5
    N,rows,_ = hidden(n,masks(n,F),8843)
    log = {}
    ans,w = public(N,rows,log)
    assert ans=="YES" and not raw.values(rows,raw.point(N,w))
    print("dense",n,N,len(rows),log)


if __name__=="__main__":
    classify()
    sharing()
    translation()
    wide()
    dense()
    received()
