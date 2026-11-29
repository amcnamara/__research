"""Literal transfer traces, complete edge matchings and guard-order controls."""

from collections import Counter
from decimal import Context, ROUND_FLOOR, MAX_EMAX, MIN_EMIN
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import prod
from operator import add, mul
from random import Random
from types import SimpleNamespace

from alternating_cycle_distance_for_dense_gibbs_checks import is_matching
from coherent_named_orientations_on_guarded_covers import PairedDictionary,flat_paired_cover
from local_terms_on_guarded_matching_covers import source_clauses
from rounding_partly_active_guarded_matchings import GuardDecoder
from sampling_the_full_weighted_guard_cover import (
    GuardSampler,NativeGuard,Table,cell_boundary,decimal_parts,elimination_profile,recover_cells)


@lru_cache(maxsize=1024)
def literal_packet(bits, signs, strength):
    """Third positions omitted from bits are singleton sites summed by their packet choice."""
    return sum(1 << (strength*sum((bit^sign)==(i==choice)
                                  for i,(bit,sign) in enumerate(zip(bits,signs,strict=True))))
               for choice in range(3))


@lru_cache(maxsize=1024)
def literal_clause(signs, external, beta):
    guard,*occ = external
    def wire(a,b):
        return literal_packet((a,b),(0,1),beta)
    def loop(a,b):
        return wire(a,b)*wire(b,a)
    msgs = []
    for x,neg in zip(occ,signs,strict=True):
        msgs.append([sum(loop(v,z)*literal_packet((z,x),(0,1^neg),beta)
                         for z in range(2)) for v in range(2)])
    middle = [sum(loop(v,z)*literal_packet((z,c,guard),(0,0,1),beta)*msgs[2][c]
                  for z,c in product(range(2),repeat=2)) for v in range(2)]
    return sum(literal_packet((a,b,v),(0,0,1),beta)*msgs[0][a]*msgs[1][b]*middle[v]
               for a,b,v in product(range(2),repeat=3))


def literal_trace(rows,n,beta,*,digits=None,prime=None,guard_word=None):
    """Multiply along the actual emission order, retaining each old ring and the common guard."""
    if prime is not None:
        plus = lambda a,b:(a+b)%prime
        times = lambda a,b:(a*b)%prime
        conv = lambda a:a%prime
    elif digits is None:
        plus,times,conv = add,mul,int
    else:
        ctx = Context(prec=digits,rounding=ROUND_FLOOR,Emin=MIN_EMIN,Emax=MAX_EMAX)
        plus,times,conv = ctx.add,ctx.multiply,ctx.create_decimal
    size = 1<<(n+1)
    degrees = Counter(abs(v)-1 for row in rows for v in row)
    strength = [max(1,degrees[i]//2) for i in range(n)]+[1]
    wire = [[[conv(literal_packet((a,b),(0,1),beta*w)) for b in range(2)] for a in range(2)]
            for w in strength]
    events = []
    for v in range(n):
        sites = (v,n)
        diag = [conv(literal_packet(((x>>v)&1,(x>>n)&1),(0,1),beta)) for x in range(size)]
        events.append((sites,diag))
    for row in rows:
        sites = (n,*(abs(v)-1 for v in row))
        signs = tuple(int(v<0) for v in row)
        diag = [conv(literal_clause(signs,tuple((x>>v)&1 for v in sites),beta)
                     << (beta*((x>>n)&1))) for x in range(size)]
        events.append((sites,diag))
    if guard_word is not None:
        if type(guard_word) is not int or not 0<=guard_word<1<<len(events):
            raise ValueError("one fixed guard bit is required at each variable or clause event")
        for j,(_,diag) in enumerate(events):
            for x in range(size):
                if (x>>n)!=((guard_word>>j)&1):
                    diag[x] = conv(0)
    pairs = [[(a,a+(1<<v)) for a in range(size) if not (a>>v)&1] for v in range(n+1)]
    z = conv(0)
    for anchor in range(size):
        arr = [conv(0)]*size
        arr[anchor] = conv(1)
        for sites,diag in events:
            for v in sites:
                (aa,ab),(ba,bb) = wire[v]
                for i,j in pairs[v]:
                    x,y = arr[i],arr[j]
                    arr[i] = plus(times(x,aa),times(y,ba))
                    arr[j] = plus(times(x,ab),times(y,bb))
            arr = [times(a,b) for a,b in zip(arr,diag,strict=True)]
        z = plus(z,arr[anchor])
    if digits is None:
        return z,z
    # One factor conversion per wire or diagonal along a product, one multiply and add
    # per two-state wire, one multiply per diagonal, then at most size trace additions.
    h = 10**(digits-1)
    errors = 4*sum(len(sites)+1 for sites,_ in events)+size+1
    m,e = decimal_parts(z)
    lo = m*10**e
    return lo,(lo*h)//(h-errors)


def geometry():
    rng = Random(891374)
    stats = []
    for t in (2,4,8,16):
        s,n = 2*t,6*t
        base = flat_paired_cover(s)
        perms = [rng.sample(range(s),s) for _ in range(3+len(base))]
        dic = PairedDictionary(base,perms[:3],perms[3:])
        hidden = rng.randrange(1<<(3*t))
        shuffled = source_clauses(dic.actual_cover(hidden))
        cells = recover_cells(shuffled,n)
        for i in range(3):
            for u in range(t):
                x,y = perms[i][2*u:2*u+2]
                assert cells.variables[i*s+x] == cells.variables[i*s+y]
        for u in range(t):
            for i in (1,2):
                assert cells.variables[perms[0][2*u]] == cells.variables[i*s+perms[i][2*u]]
            nextcell = cells.variables[perms[0][2*((u+1)%t)]]
            assert nextcell == (cells.variables[perms[0][2*u]]+1)%t
        rows = list(source_clauses(PairedDictionary(base).actual_cover(hidden)))
        crossed = [2*j+b for u in range(t//2) for b in range(2) for j in (u,u+t//2)]
        widths = []
        for variant in (rows, [rows[i] for i in crossed]+rows[s:],shuffled):
            cells = recover_cells(variant,n)
            g = NativeGuard(variant,n,0)
            natural,folded = (cell_boundary(g.graph,cells,seq) for seq in
                              (tuple(range(t)),tuple(j for u in range(t//2) for j in (u,u+t//2))))
            assert natural[1]==8*len(base)+12
            if variant is rows:
                assert natural[0] <= 2*natural[1]
            elif variant != shuffled:
                assert natural[0]>=t and folded[0]<=4*folded[1]
                for offset in range(t):
                    half = {(i+offset)%t for i in range(t//2)}
                    first = [g.factors.clause_guards[i] for i in range(s)]
                    for index in range(0,s,2):
                        u,v = first[index:index+2]
                        assert v in g.graph[u]
                        assert (cells.emitted(u) in half)!=(cells.emitted(v) in half)
            widths.append((natural[0],folded[0]))
        stats.append((t,widths))
    return stats


def permutation_minor():
    rng = Random(75589)
    t = 8
    s,n = 2*t,6*t
    base = flat_paired_cover(s)
    rows = list(source_clauses(base))
    permutations = [rng.sample(range(t),t) for _ in base]
    for batch,f in enumerate(permutations):
        group = rows[batch*s:(batch+1)*s]
        rows[batch*s:(batch+1)*s] = [group[j] for u in range(t) for j in (2*u,2*f[u]+1)]
    cells = recover_cells(rows,n)
    g = NativeGuard(rows,n,0)
    branch = [set() for _ in range(t)]
    for h in range(len(rows)):
        a = 3*n+15*h
        branch[cells.clauses[h]].update((a+5,a+7,a+10))
    for v in range(2*s):
        branch[cells.variables[v]].add(3*v)
    for vertices in branch:
        seen = {min(vertices)}
        work = list(seen)
        while work:
            for v in (g.graph[work.pop()]&vertices)-seen:
                seen.add(v)
                work.append(v)
        assert seen==vertices
    witnessed = set()
    for j,f in enumerate(permutations):
        for u,v in enumerate(f):
            a,b = g.factors.clause_guards[j*s+2*u:j*s+2*u+2]
            assert a in branch[u] and b in branch[v] and b in g.graph[a]
            if u!=v:
                witnessed.add(tuple(sorted((u,v))))
    # This seed has an explicit K_8 subgraph in the contracted minor.
    assert len(witnessed)==t*(t-1)//2
    return sum(map(len,branch)),len(witnessed)


def finite():
    rng = Random(165421)
    counts = []
    for rows,n in ((((1,-2,3),),3),(tuple(product((1,-1),(2,-2),(3,-3))),3)):
        for beta in (1,256):
            native = NativeGuard(rows,n,beta)
            s = GuardSampler(native)
            committed = s.contract(None).integer_lower
            expected,_ = literal_trace(rows,n,beta)
            assert committed==expected
            d = GuardDecoder(native.parent)
            for _ in range(4):
                x,p = s.draw(rng)
                matching = native.matching(x,p,d)
                assert is_matching(d.repairs.graph,matching) and d.decode(matching).cost==native.energy(x,p)
                atom = s.score(x,p)
                lo,hi = s.score_bounds(x,p,s.digits)
                assert lo<=atom<=hi and atom==Fraction(1<<(beta*(native.ceiling-d.decode(matching).cost)),expected)
            counts.append((len(rows),beta,committed.bit_length()))
    return counts


def refinement():
    # For U in the cell containing 1/7, the unread tail has success probability 4/7.
    native = SimpleNamespace(graph={0:set()},tables=[Table((0,),(6,1))],ceiling=3,beta=1,
                             factors=SimpleNamespace(source=SimpleNamespace(shared=(0,))),
                             contacts=(),complete=lambda x,r:x)
    class Prefix:
        def __init__(self,tail):
            self.tail = tail
        def getrandbits(self,k):
            assert k==32
            return (1<<k)//7
        def randrange(self,total):
            assert total==7
            return self.tail
    sampler = GuardSampler(native,order=(0,),digits=5)
    assert [sampler.draw(Prefix(j)) for j in range(7)]==[1,1,1,1,0,0,0]
    assert set(sampler.plans)=={5,None}


def full_flat():
    rng = Random(15743)
    rows = source_clauses(flat_paired_cover(2))
    cells = recover_cells(rows,6)
    for beta in (1,256):
        native = NativeGuard(rows,6,beta)
        sampler = GuardSampler(native,cells)
        d = GuardDecoder(native.parent)
        x,p = sampler.draw(rng)
        matching = native.matching(x,p,d)
        assert is_matching(d.repairs.graph,matching)
        e = d.decode(matching).cost
        assert e==native.energy(x,p)
        # Disjoint direct summation of the four private equality pairs at each old clause.
        for row,(_,_,conditionals) in zip(rows,native.local,strict=True):
            signs = tuple(int(v<0) for v in row)
            for a,weights in enumerate(conditionals):
                assert sum(weights)==literal_clause(signs,tuple((a>>k)&1 for k in range(4)),beta)
        if beta==1:
            other,_ = literal_trace(rows,6,beta)
            assert sampler.score(x,p)==Fraction(1<<(beta*(native.ceiling-e)),other)
        else:
            lo,hi = sampler.contract(sampler.digits).integer_bounds()
            ref_lo,ref_hi = literal_trace(rows,6,beta,digits=34)
            assert max(lo,ref_lo)<=min(hi,ref_hi)
            ground = sum(prod(sum(((w>>(abs(v)-1))&1) == (v>0) for v in row) for row in rows)
                         for w in range(64))
            unit = 1<<(beta*native.ceiling)
            assert ground==524288 and ground*unit<=hi<(ground*unit)+(unit>>50)
            a = native.atom_integer(x,p)
            low,high = sampler.score_bounds(x,p,sampler.digits)
            assert max(low,Fraction(a,ref_hi))<=min(high,Fraction(a,ref_lo))
            assert high*10**20 < low*(10**20+1)
        print("flat full state",beta,len(native.factors.source.shared),len(p),
              elimination_profile(native.graph,sampler.order),e,flush=True)
        del d,sampler,native
    prime = 1000000007
    permuted = tuple(row for j in range(16)
                     for row in (rows[2*j:2*j+2][::-1] if j%3==0 else rows[2*j:2*j+2]))
    residues = tuple(literal_trace(r,6,256,prime=prime)[0] for r in (rows,permuted))
    assert residues[0] != residues[1]
    native = NativeGuard(permuted,6)
    sampler = GuardSampler(native,recover_cells(permuted,6))
    x,p = sampler.draw(rng)
    d = GuardDecoder(native.parent)
    matching = native.matching(x,p,d)
    assert d.decode(matching).cost==native.energy(x,p)
    independent = literal_trace(permuted,6,256,digits=34)
    registered = sampler.contract(sampler.digits).integer_bounds()
    assert max(independent[0],registered[0]) <= min(independent[1],registered[1])
    print("reordered full state",len(p),native.energy(x,p),"distinct integer masses modulo",prime,residues)


if __name__ == "__main__":
    refinement()
    print("original literal counts and matching checks",finite(),flush=True)
    print("measured natural/folded boundaries",geometry(),flush=True)
    print("disjoint branch-set vertices and K8 edges",permutation_minor(),flush=True)
    full_flat()
