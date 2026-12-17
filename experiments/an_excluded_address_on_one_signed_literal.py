"""A one-sided public cut on the r1871 layout, including failed guesses.

Reader input is only the arity and proper signed ternaries. The generator
and the verification of both words are separate at the bottom of the file.
"""
from collections import defaultdict, Counter
from dataclasses import dataclass
from functools import lru_cache, cached_property
from fractions import Fraction
from random import Random
from bisect import bisect_left

from choosing_after_projection_on_the_legal_public_fibres import (
    Changes, Cut, collect, eliminate, incidence, insert, legal, parity, project,
    separate,
)
from filtering_the_public_prefix_before_choosing_its_difference import impose
from calibrating_the_parity_on_all_balanced_public_masks import quotient, calibrated


@lru_cache(maxsize=256)
def implied(allowed):
    if not allowed:
        raise ValueError("empty ternary table")
    for_check = [i for i in range(8) if allowed>>i&1]
    out = []
    for row in range(1,8):
        s = {parity(row&x) for x in for_check}
        if len(s)==1:
            out.append((row,s.pop()))
    return tuple(out)


def trial(tables, lit):
    """Affine consequences of each scope AFTER the trial."""
    rows = {}
    impose(rows,1<<(abs(lit)-1),int(lit>0))
    for scope,mask in tables.items():
        if abs(lit) in scope:
            j = scope.index(abs(lit))
            mask &= (170,204,240)[j] ^ (255 if lit<0 else 0)
        for r,v in implied(mask):
            a = sum(1<<(t-1) for j,t in enumerate(scope) if r>>j&1)
            impose(rows,a,v)
    return rows


def compact(n,tables,proj):
    """Compress the common affine hull, carrying the inhomogeneous bit."""
    base = {}
    scopes = defaultdict(list)
    for scope,mask in tables.items():
        for t in scope:
            scopes[t].append((scope,mask))
        for r,v in implied(mask):
            impose(base,sum(1<<(t-1) for j,t in enumerate(scope) if r>>j&1),v)
    forms = [0]
    def reduce_row(row):
        form = 0
        while row:
            lo = row&-row
            form ^= forms[lo.bit_length()]
            row ^= lo
        return form

    dim = 0
    for j in range(n):
        if j in base:
            row,b = base[j]
            forms.append(reduce_row(row^(1<<j))^b)
        else:
            dim += 1
            forms.append(1<<dim)
    return forms,scopes,[reduce_row(r) for r in proj]


def small_trial(forms,scopes,lit):
    rows = {}
    j = abs(lit)
    g = forms[j]
    impose(rows,g>>1,(g&1)^int(lit>0))
    for scope,m in scopes[j]:
        a = scope.index(j)
        allowed = m & ((170,204,240)[a] ^ (255 if lit<0 else 0))
        for row,c in implied(allowed):
            f = 0
            for i,t in enumerate(scope):
                if row>>i&1:
                    f ^= forms[t]
            impose(rows,f>>1,(f&1)^c)
    return rows


def coimage(axes,periods):
    """Matrix with kernel the free period space, in exterior numbering."""
    pivots = {}
    for x in periods:
        insert(pivots,x)
    columns = [project(pivots,1<<i) for i in range(len(axes))]
    return [sum(1<<(t-1) for t,c in zip(axes,columns) if c>>j&1)
            for j in range(len(axes))]


def possible(rows, projection, representative,compact=False):
    a = rows.copy()
    try:
        for j,r in enumerate(projection):
            if compact:
                impose(a,r>>1,((representative>>j)^r)&1)
            else:
                impose(a,r,representative>>j&1)
    except ValueError:
        return False
    return True


@dataclass
class Printed:
    names: tuple
    tables: dict
    groups: tuple
    vectors: tuple
    fibres: dict
    projection: list

    @cached_property
    def reduced(self):
        return compact(len(self.names),self.tables,self.projection)

    def exclusions(self,lit,direct=False):
        """Signed literal on the original public numbering."""
        j = 1+bisect_left(self.names,abs(lit))
        assert self.names[j-1]==abs(lit)
        s = j if lit>0 else -j
        try:
            if direct:
                projection = self.projection
                rows = trial(self.tables,s)
            else:
                forms,scopes,projection = self.reduced
                rows = small_trial(forms,scopes,s)
        except ValueError:
            return self.vectors
        return tuple(v for v in self.vectors
                     if not any(possible(rows,projection,z,not direct) for z in self.fibres[v]))

    def physical(self,mask):
        return sum(g for i,g in enumerate(self.groups) if mask>>i&1)

    def correct(self,lit,v,mask,pick=0):
        """The caller must check v in exclusions(lit)."""
        out = self.physical(mask)
        if not parity(mask&v):
            return Cut(out,(),0)
        i = (v&-v).bit_length()-1
        g = self.groups[i]
        # Entire groups can have many positions. With a common control,
        # only ONE position may be toggled for a two-name correction.
        for _ in range(pick):
            g &= g-1
        if not g:
            return Cut(out,(),0)
        j = (g&-g).bit_length()-1
        return Cut(out,(abs(lit)-1,j),8 if lit>0 else 4)


def printed(n,H,power=5):
    d,sites,active = separate(n,H)
    if d<4 or len(active)!=d or d&(d-1) or d>2*n.bit_length()**2:
        return
    active = sorted(active)
    names = tuple(sorted(sites))
    ids = {v:1+i for i,v in enumerate(names)}
    exterior = [c for c in H if all(abs(t) in sites for t in c)]
    local = [tuple(ids[abs(t)] if t>0 else -ids[-t] for t in c) for c in exterior]
    rels,_ = eliminate(len(names),local,[ids[t] for t in active])
    del local
    periods,trace,points = legal(d,rels,n**power)
    if not points:
        return
    proj = coimage([ids[v] for v in active],periods)
    loops = tuple(incidence(n,H))
    if len(loops)!=d or sites.intersection(loops):
        return
    packet = Changes(n,H,sites,active,loops).packet
    P = collect(loops,trace,periods,points,packet,n**power)
    groups,V = quotient(P,n**(2*512))
    parts = [sum(1<<j for j,t in enumerate(loops) if (g>>(t-1))&1)
             for g in groups]
    fibres = defaultdict(list)
    for z,w in zip(points,packet(points),strict=True):
        v = sum(parity(w&t)<<a for a,t in enumerate(parts))
        if v:
            fibres[v].append(z)
    if set(V)!=fibres.keys():
        return
    tables = defaultdict(lambda:255)
    for c in exterior:
        row = sorted(c,key=abs)
        names3 = tuple(ids[abs(t)] for t in row)
        tables[names3] &= ~(1<<sum(int(t<0)<<j for j,t in enumerate(row)))
    return Printed(names,tables,groups,V,dict(fibres),proj)


def choose(n,H,bits):
    """One literal trial, even on unpromised inputs."""
    try:
        p = printed(n,H)
        idx = bits((len(p.names)-1).bit_length())
        lit = p.names[idx]*(1-2*bits(1))
        v = p.vectors[bits((len(p.vectors)-1).bit_length())]
        if v in p.exclusions(lit):
            pick = bits((p.groups[0].bit_count()-1).bit_length())
            return p.correct(lit,v,bits(len(p.groups)),pick)
    except (AttributeError, AssertionError, KeyError, IndexError, ValueError, TypeError,
            ZeroDivisionError):
        pass
    return Cut(bits(n),(),0)


def reduced():
    from checking_eight_equal_gains_on_the_signed_public_diagonal import (
        X, H, circuit, rename, relabel, satisfied, chord, high
    )
    seed = next(i for i in range(400,500) if (case:=circuit(i)) is not None)
    F,true = case
    n,C = F.full()
    perm,Q = rename(n,C,Random(847))
    del C
    print("public input",seed,n,len(Q),flush=True)
    p = printed(n,Q)
    print("exterior",len(p.names),"groups",len(p.groups),"vectors",len(p.vectors),flush=True)
    assert len(p.groups)==len(p.vectors)==8
    assert {abs(perm[j]) for j in range(1,513)}.issubset(p.names)
    assert all(t.bit_count()==1 for t in p.groups)
    assert calibrated(p.groups,p.vectors,2)
    a,b = F.pair(true)
    a,b = relabel(a,perm),relabel(b,perm)
    assert satisfied(Q,a,b)
    del Q
    actual = sum(parity((a^b)&g)<<i for i,g in enumerate(p.groups))
    assert actual in p.vectors
    print("images",p.vectors,"genuine",actual,flush=True)
    counts = Counter()
    for j in p.names:
        for lit in (j,-j):
            out = p.exclusions(lit)
            flag = int((a>>(j-1)&1)==(lit>0))
            assert not (flag and actual in out)
            counts[flag,len(out)] += 1
    print("all trials",sorted(counts.items()),flush=True)
    # Generator identifies which one of the tried literals is the negative guard.
    guard = -perm[9]
    assert guard in [j*(1 if a>>(j-1)&1 else -1) for j in p.names]
    hit = p.exclusions(guard)
    assert set(hit)==set(p.vectors)-{actual}
    assert hit==p.exclusions(guard,True)
    assert p.exclusions(-guard)==p.exclusions(-guard,True)==()
    # At each synthetic substitution g=0 is unchanged. Only one tapped
    # diagonal position and this literal are needed for the correction.
    def physical(x):
        q = chord(high(H,x))
        return sum(1<<(abs(perm[F.tags[i,i]])-1) for i in range(8) if q>>i&1)
    changes = [physical(x) for x in X]
    images = [sum(parity(c&g)<<j for j,g in enumerate(p.groups)) for c in changes]
    assert sorted(images)==list(p.vectors)
    cnt = Counter()
    for v in p.vectors:
        for mask in range(256):
            f = (p.correct(guard,v,mask) if v in hit
                 else Cut(p.physical(mask),(),0))
            for c,w in zip(changes,images):
                # The only nonlinear dependence on the common word is the guard.
                cnt[v,w] += f(a)^f(a^c)
                if w==actual:
                    assert f(a^c)==f(b)
    assert all(cnt[v,w]==(0 if v==w and v in hit else 128)
               for v in p.vectors for w in p.vectors)
    real = Fraction(sum(cnt[v,actual] for v in p.vectors),256*8)
    fake = Fraction(sum(cnt.values()),256*64)
    assert real==Fraction(1,2) and fake==Fraction(57,128)
    print("guard",guard,"excludes",hit,"scores",real,fake,"difference",real-fake)
    print("joint difference at least",(real-fake)/(2<<(len(p.names)-1).bit_length()))


def distinct_scopes():
    from testing_unequal_private_dimensions_on_two_signed_words import CORE, ok

    old = CORE[:3]+CORE[4:]
    assert [x for x in range(64) if ok(old,x)]==[43]
    tables = {}
    for c in old:
        scope = tuple(map(abs,c))
        assert scope not in tables
        tables[scope] = 255^(1<<sum((v<0)<<i for i,v in enumerate(c)))
    point = Printed(tuple(range(1,7)),tables,None,tuple(range(64)),
                    {v:[v] for v in range(64)},[1<<i for i in range(6)])
    # With *any* one literal fixed, every assignment satisfying it
    # passes the per-scope affine equations, even with no untested bits.
    for j in range(1,7):
        for lit in (j,-j):
            excluded = point.exclusions(lit)
            assert excluded==point.exclusions(lit,True)
            assert excluded==tuple(v for v in range(64)
                                   if (v>>(j-1)&1)!=(lit>0))
    print("nineteen distinct scopes; unique 43; 32 locally live at each of 12 pins")


if __name__=="__main__":
    distinct_scopes()
    reduced()
