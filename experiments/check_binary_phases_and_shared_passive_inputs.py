"""Original mixed witnesses against the two-site binary comparator."""
from hashlib import sha256
from itertools import combinations,product
from struct import pack
from random import Random
from collections import Counter

from six_trigger_contacts_with_one_shared_passive_site import (
    arm,edge_cover,encode,phases,printed,public,raw,square,
)
from dependent_parity_squares_around_one_clause import close,safe,sample
from compatible_selector_arms_on_hidden_cubic_maps import Omission
from reading_triangle_components_before_a_physical_pin import emit,observe,value

def mixed_examples():
    # Two cycles of implications forcing opposite values of parity 0.
    for positive in (False,True):
        hyp = [(0,1,0,1),(1,2,0,1),(2,0,0,0),
               (0,3,1,1),(3,4,0,1),(4,0,0,0 if positive else 1)]
        names = [4<<(2*j) for j in range(5)]
        yield positive, printed(12,[square(names[i],names[j],l,r)
                                    for i,j,l,r in hyp],sum(2*i for i in names))
    # A cycle of three inequalities, or two inequalities and one open contact.
    for positive in (False,True):
        P = [4<<(2*j) for j in range(3)]
        D = [256<<(3*j) for j in range(3)]
        contacts = []
        for j,d in enumerate(D):
            contacts.extend([arm(P[j-1],d,0),arm(P[j],d,0,int(not (positive and j==2)))])
        yield positive, printed(17,contacts,2*sum(P)+4*sum(D))


def sparse(N,rows):
    obs = observe(N,rows)
    n = len(obs.variables)
    H = close(n,obs.H)[0]
    report = {}
    verdict,w = phases(n,H,report)
    tries = 0
    if verdict=="OPEN":
        verdict,w,tries = edge_cover(n,H)
    plan = {}
    old,_ = safe.decide(n,H,len(raw.parts(raw.links(n,H))),plan)
    assert old==verdict
    x = None if w is None else obs.lift(w)
    if x is not None:
        assert not any(value(N,x,r) for r in rows)
    return verdict,x,tries,plan["cases"],report


def mixed():
    for good,(n,H,F,B) in mixed_examples():
        assert close(n,F)[0]==set(H)
        N,rows,labels,p = emit(n,F,2,19866)
        h = sha256()
        for row in rows:
            h.update(pack("<I"+"Q"*len(row),len(row),*row))
        answer,x,tries,old,log = sparse(N,rows)
        assert answer==("YES" if good else "NO")
        assert bool(x)==good
        if x is not None:
            w = sum(x[p]<<k for k,p in enumerate(labels))
            assert all(w&m!=a for m,a in H)
        print("mixed",n,len(H),len(F),N,len(rows),h.hexdigest(),answer,
              tries,old,log,sha256(x[1:]).hexdigest() if x else "-")


def section(cnf,uses,v):
    """An actual old witness for a satisfying source word, offset zero."""
    w = 0
    for i,group in uses.items():
        w |= 2*sum(group)*(v>>i&1)
    for k,clause in enumerate(cnf):
        j = next(j for j,(i,b) in enumerate(clause) if v>>i&1!=b)
        pat = 2<<17
        for a in range(j+1):
            pat |= 3<<(2*a)
        for a,(i,b) in enumerate(clause):
            if a>j and v>>i&1==b:
                pat |= 4<<(8+3*a)
        w |= pat << (20*k)
    return w


def closure(n,F):
    """Row reduce only differences with the first indicator on the same scope."""
    def indicator(m,v):
        out = 0
        a = m^v
        while True:
            key = v|a
            if key!=m:
                idx = ids.setdefault(key,len(ids))
                out |= 1<<idx
            if not a:
                return out
            a = (a-1) & (m^v)
    pivot = {}
    ids = {}
    rows = []
    for m,v in F:
        t = indicator(m,v)
        if m in pivot:
            rows.append(t^pivot[m])
        else:
            pivot[m] = t
    Q = raw.Span(rows)
    out = set()
    for m,t in pivot.items():
        a = m
        while True:
            if not Q.residue(indicator(m,a)^t):
                out.add((m,a))
            if not a:
                break
            a = (a-1)&m
    return out,len(Q.basis)


def comparisons():
    for k in [1,2,7,8]:
        cnf = sample(k)
        (n,H,F,B),uses = encode(cnf,0)
        z = Omission(n,H)
        S = z.system
        assert not raw.unsplit(n,S).basis
        assert all(z.independent([a]) for a in z.groups)
        assert closure(n,F)==(set(H),z.rank)
        assert all((c&B).bit_count()==1 and (c&sum(S)).bit_count()==2 and
                   c.bit_count()<=3 for c in raw.parts(S))
        r = {}
        safe.plan(n,H,B.bit_count(),r)
        if k>1:
            assert r["fixed"]==0 and len(r["pending"])==B.bit_count()
        for v in range(k,8):
            w = section(cnf,uses,v)
            assert all(w&m!=a for m,a in H)
        print("clause",k,n,len(H),len(F),z.rank,B.bit_count(),len(r["pending"]))
        if k==1:
            assert close(n,F)[0]==set(H)
            table = Counter(sum((1<<i)*((w&3*D[0]).bit_count()%2)
                                for i,D in uses.items()) for w in range(1<<n)
                            if all(w&m!=a for m,a in H))
            assert set(table)==set(range(1,8))
            print("all words",table)


def random_squares():
    rng = Random(8597)
    results = Counter()
    for k in range(2,7):
        for _ in range(40):
            n = 2*k
            edges = list(combinations([1<<(2*i) for i in range(k)],2))
            H = printed(n,[square(i,j,rng.randrange(2),rng.randrange(2)) for i,j in
                           rng.sample(edges,rng.randint(1,len(edges)))],
                        2*sum(1<<(2*i) for i in range(k)))[1]
            flip = rng.getrandbits(n)
            perm = rng.sample(range(n),n)
            def act(m):
                return sum(1<<perm[t] for t in raw.bits(m))
            G = [(act(m),act(v^(m&flip))) for m,v in H]
            rng.shuffle(G)
            ans,w = phases(n,G)
            yes = any(all(y&m!=v for m,v in G) for y in range(1<<n))
            assert ans==("YES" if yes else "NO")
            assert w is None or all(w&m!=v for m,v in G)
            results[ans] += 1
    print("translations and permutations",results)


def dense():
    from check_mixing_the_affine_information_in_a_fixed_polar_map import hidden
    from check_horn_deletions_that_change_under_identical_mixed_rows import masks
    n,H,F,_ = printed(6,[square(4,16,0,1)],40)
    N,rows,_ = hidden(n,masks(n,F),184170)
    verdict,w = public(N,rows)
    assert verdict=="YES" and not raw.values(rows,raw.point(N,w))
    print("dense",n,len(H),N,len(rows),verdict)


if __name__=="__main__":
    random_squares()
    comparisons()
    dense()
    mixed()
