"""Replay both injections on signed, six-use triples including the sorted pools."""

from collections import Counter
from itertools import product
from random import Random

from check_exact_prism_sampling_across_late_sat_branches import ActiveFiber, BlueSearch, SignedPaths
from reading_one_blue_branch_in_a_serial_prism import amplified, precision_size


def test(word,clauses):
    return all(any(word[abs(x)-1]^(x<0) for x in row) for row in clauses)


def check_formula(formula,old):
    return all(any(old[abs(x)-1]^(x<0) for x in row) for row in formula)


class Exchange:
    """Identify the changing coordinates, then test only actual signed rows."""

    def __init__(self,n,formula,k):
        g,self.z = amplified(n,formula,k)
        self.g,self.k = g,k
        self.n,self.formula = n,formula
        m = len(formula)
        b = n+1+m
        assert 4*(b+k)>=8*m+2*k
        assert len(g.routes.branches)==b+k and not g.routes.extra
        assert len(g.clauses)==2*g.N
        assert sorted(set(Counter(abs(x) for r in g.clauses for x in r).values()))==[6]
        assert len({frozenset(map(abs,r)) for r in g.clauses})==len(g.clauses)
        self.easy = tuple(g.encode([1]*(b+k)))
        assert self.easy[self.z-1] and test(self.easy,g.clauses)
        V = g.positions
        L = 2*k+6*m
        self.h = h = 14*m+4*b
        self.old = set(V[2*k:L])|set(V[L+2*k:L+2*k+8*m+4*b])
        assert len(self.old)==h
        self.shared = set(V[:2*k])
        self.strip = []
        self.erase = set()
        self.pool = set(g.pools[0]+g.pools[1])
        rails = list(map(set,g.rails))
        heads = {(u,q):(x,y) for u,q,x,y in g.heads}
        assert len(g.rails[0])==10*k+6*m+8*b+3
        assert len(g.pools[0])==14*k+6*m+12*b+2
        for j,f in enumerate((4*m,b)):
            offset = k+f+2
            q = g.pools[j]
            strip = q[offset:offset+2*k]
            self.strip.append(strip)
            self.erase.update((q[offset-1],q[offset+2*k]))
            assert 2*(offset+2*k-1)+3<len(rails[0])
            for i,v in enumerate(strip):
                x,y = heads[v,1-j]
                assert x in rails[1-j] and y==V[i]
        self.contacts = set(self.strip[0]+self.strip[1])
        for u,q,x,y in g.heads:
            sites = {u,x,y}
            if sites & self.old:
                self.erase.update(sites & self.pool)
            if {x,y} & self.contacts and u not in self.pool:
                assert u in rails[q]
        assert not self.erase & self.contacts and len(self.erase)<=6*h+4
        self.keep = sorted(set(range(g.N))-self.erase-self.contacts-self.old-self.shared)
        self.boundary = sorted(self.erase|self.old)
        self.choices = {v:j for j,s in enumerate(g.pools) for v in s}

    def easy_code(self,word):
        assert word[self.z-1] and test(word,self.g.clauses)
        assert tuple(word[v] for v in self.g.positions[:2*self.k])==(0,1)*self.k
        retained = tuple(word[v] for v in self.keep)
        boundary = tuple(word[v] for v in self.boundary)
        p,q = self.strip
        assert all(not word[u] for u in p[::2])
        assert all(word[u] for u in q[1::2])
        digits = tuple(2*word[u]+word[v] for u,v in zip(p[1::2],q[::2],strict=True))
        return retained,boundary,digits

    def easy_variant(self,digits):
        out = list(self.easy)
        p,q = self.strip
        for i,a in enumerate(digits):
            out[p[2*i+1]],out[q[2*i]] = divmod(a,2)
        assert self.easy_code(out)[2]==tuple(digits)
        return tuple(out)

    def base(self,old):
        assert len(old)==self.n and check_formula(self.formula,old)
        aux = [old[abs(x)-1]^(x<0) for x,y,z in self.formula]
        return tuple(self.g.encode([*old,0,*aux]+[1]*self.k))

    def restore(self,retained,base,digits):
        g = self.g
        word = list(base)
        for v,x in zip(self.keep,retained,strict=True):
            word[v] = x
        assert all(word[v]==self.choices[v] for v in self.erase)
        p,q = self.strip
        for i,a in enumerate(digits):
            first,pair = divmod(a,3)
            word[p[2*i]] = first
            word[q[2*i+1]] = int(pair!=0)
            word[g.positions[2*i+1]] = int(pair==2)
        assert word[self.z-1]==0 and word[:2]==[1,0] and test(word,g.clauses)
        assert tuple(word[v] for v in self.keep)==retained
        return tuple(word)


def actual_easy(e,rng):
    p = SignedPaths(e.g.clauses)
    core = {x:e.easy[x-1] for x in p.core}
    f = ActiveFiber(p,core)
    assert f.mass>=4**e.k
    for rank in (0,f.mass-1,rng.randrange(f.mass)):
        u = f.unrank(rank)
        yield tuple(u[x] for x in range(1,e.g.N+1))


def finite():
    rng = Random(5251)
    stats = Counter()
    for k in (1,2,3):
        for clause in product((1,-1),repeat=3):
            e = Exchange(1,(clause,),k)
            words = set(e.easy_variant(d) for d in product(range(4),repeat=k))
            assert len(words)==4**k
            stats["easy canonical"] += len(words)
            words.update(actual_easy(e,rng))
            encoded = {e.easy_code(w) for w in words}
            assert len(encoded)==len(words)
            keep = {a for a,b,c in encoded}
            base = e.base([int(1 in clause)])
            restored = {e.restore(a,base,d) for a in keep for d in product(range(6),repeat=k)}
            assert len(restored)==len(keep)*6**k
            stats["restored"] += len(restored)
    print("complete local alphabets",dict(stats),flush=True)

    # Count both arms from the signed triples, with every lock and pool choice.
    for k in (1,2):
        e = Exchange(1,((1,-1,-1),),k)
        p = SignedPaths(e.g.clauses)
        masses = [0,0]
        groups = [0,0]
        for w in BlueSearch(p).groups():
            f = ActiveFiber(p,w)
            masses[w[e.z]] += f.mass
            groups[w[e.z]] += 1
            if w[e.z]:
                u = f.unrank(f.mass-1)
                a = e.easy_code(tuple(u[x] for x in range(1,e.g.N+1)))[0]
                e.restore(a,e.base([0]),[5]*k)
        assert masses[0]>=6**k and masses[1]>=4**k
        print("k, core counts, masses, z=0 fraction",k,groups,masses,
              (masses[0]+2)/(sum(masses)+3),flush=True)


def large():
    rng = Random(525100)
    for p in (8,40):
        for x in (-1,1):
            f = ((1,1,1),(x,-1,-1))
            k = precision_size(1,len(f),p)
            e = Exchange(1,f,k)
            B = 7*e.h+4
            assert 2**(B+p+1)*4**k<=6**k
            assert any(check_formula(f,[b]) for b in range(2))==(x==1)
            g = e.g
            a = e.easy_code(e.easy_variant([rng.randrange(4) for _ in range(k)]))[0]
            if x==1:
                for d in ([i]*k for i in range(6)):
                    e.restore(a,e.base([1]),d)
                e.restore(a,e.base([1]),[rng.randrange(6) for _ in range(k)])
            print("p, k, final sites, signed rows, h, erased, YES",
                  p,k,g.N,len(g.clauses),e.h,len(e.erase),x==1,flush=True)


if __name__=="__main__":
    finite()
    large()
