"""An ordinary signed print at two successor wirings and their joint intersection."""

from collections import Counter
from fractions import Fraction as F
from functools import cache
from math import comb, prod
from random import Random

from check_a_single_service_exchange_in_the_three_partition_sat_prism import folded, successor_instance
from check_signed_continuations_on_numbered_prism_ports import (
    COLD_CELL, NumberedCyclicSAT, bits, checked_repeated_words, grid_weight, independent_set_print,
    literal_loss, minima, parity, physical_pins, received_bundles, stream_digest, triangle_rich_cubic,
)
from measuring_supported_affine_codes_on_planar_sat_ornaments import physical_spin_check


def make(decorated):
    """Generate just the stable-order pair. Apply one sign transport to both instances."""
    (yes,spin),(no,same) = (successor_instance(folded(i),True) for i in (0,1))
    assert spin==same and yes.probe==no.probe
    rich,_ = triangle_rich_cubic(yes.prism)
    case = independent_set_print(rich,decorated,repeats=1,seed=21022+decorated)
    pins = physical_pins(case,case.frame(0,Random(48381)))
    toggles,default = set(),dict(pins)
    for j in range(len(rich)):
        ids,base = physical_spin_check(case,(j,),0)
        if base:
            toggles.add(ids[0])
        assert len(ids)==30 and default.keys().isdisjoint(ids)
        default.update(dict.fromkeys(ids,0))
        default[ids[0]] = (spin>>j)&1
    def convert(job):
        rows,probe = job.physical(case)
        assert toggles.isdisjoint(probe)
        return tuple(((u,v),b^(u in toggles)^(v in toggles)) for (u,v),b in rows),probe
    before,left = convert(yes)
    after,right = convert(no)
    assert left==right and pins.keys().isdisjoint(toggles)
    data = case.native.printed
    del case
    print("printed",decorated,len(data),stream_digest(data),len(toggles),left,flush=True)
    printed = [tuple(-v if abs(v) in toggles else v for v in row) for row in data]
    return printed,pins,before,after,left,default


def read(printed,pins):
    """Reparse signed microscopic triples after switching the free physical gauges."""
    reader = NumberedCyclicSAT(printed)
    ref = reader.condition(reader.read_pins(pins),grid_weight(COLD_CELL)**1551)
    assert ref.spins.N==760 and ref.spins.n==40 and len(ref.ends)==60
    assert ref.spins.floor==-320 and not ref.spins.field and not ref.spins.uncut
    assert ref.spins.q*(1<<760)<F(1,1<<100)
    bundles = received_bundles(reader.native,ref)
    assert len(bundles)==760 and {len(g) for g,t in bundles}=={30}
    digest = stream_digest(printed)
    print("received",reader.native.decorated,len(printed),digest,
          len(pins),Counter(t for g,t in bundles),ref.spins.shore,flush=True)
    assert len(pins)==68400 and len(printed)==(3705000 if reader.native.decorated else 2815800)
    assert not any(t for _,t in bundles)
    assert digest==("068f73bf24e61092c378fee052af19f138d0fe5024e66d5b2b0510de7d2e498a"
                    if reader.native.decorated else
                    "6521d0f80dda6450360e4009f4b51f3aad46ed73e9b1b4f5db9de3a96d573bba")
    return reader,ref,bundles


class Projection:
    """First pivot on physical names, then on logical coefficients, allowing repeated pairs."""
    def __init__(self,bundles,observed,readings=()):
        self.names = sorted(u for names,_ in bundles for u in names)
        pos = {u:i for i,u in enumerate(self.names)}
        assert len(pos)==len(self.names)
        self.left,logical = {},{}
        self.inconsistent = False
        def insert(sites,mask,b):
            targets = sum(1<<pos[i] for i in sites)
            while targets:
                lead = targets & -targets
                if lead not in self.left:
                    self.left[lead] = targets,mask,b
                    return
                x,m,t = self.left[lead]
                targets ^= x
                mask ^= m
                b ^= t
            while mask:
                lead = mask & -mask
                if lead not in logical:
                    logical[lead] = mask,b
                    return
                m,t = logical[lead]
                mask ^= m
                b ^= t
            self.inconsistent |= bool(b)
        for sites,b in observed:
            insert(sites,0,b)
        self.received = len(self.left)
        for u,b in readings:
            insert((u,),0,b)
        for j,(sites,b) in enumerate(bundles):
            insert(sites,1<<j,b)
        self.constraints = tuple(sorted(logical.values()))
        self.dimension = len(self.names)-len(self.left)

    def extend(self,spin):
        assert not self.inconsistent
        assert all((spin&mask).bit_count()%2==b for mask,b in self.constraints)
        raw = 0
        for pivot,(row,mask,b) in sorted(self.left.items(),reverse=True):
            if ((row&raw).bit_count()+(spin&mask).bit_count()+b)%2:
                raw |= pivot
        return {u:(raw>>i)&1 for i,u in enumerate(self.names)}


def count(ref,old,constraints):
    """Independent exact sum on actual twelve-bit words, branching only at violated products."""
    for row,b in constraints:
        if row.bit_count()>2:
            assert row.bit_count()==4
            u,v,_,_ = bits(row)
            half = (1<<u)|(1<<v)
            rest = tuple(t for t in constraints if t!=(row,b))
            runs = [count(ref,old,rest+((half,x),(row^half,b^x))) for x in (0,1)]
            return (sum(n for n,_,_ in runs), next((w for n,w,_ in runs if n),None),
                    sum(k for _,_,k in runs))
    n = ref.spins.n
    states = [minima((old>>a)&1,(old>>b)&1) for a,b in ref.ends]
    start = (7,)*len(states)
    tests = []
    for row,b in constraints:
        touched = sorted({(j-n)//12 for j in bits(row)})
        assert min(touched)>=0 and len(touched)<=2
        masks = []
        for k in touched:
            mask = (row>>(n+12*k))&4095
            masks.append(sum(((w&mask).bit_count()%2)<<i for i,w in enumerate(states[k])))
        if len(touched)==1:
            i, = touched
            a, = masks
            start = start[:i]+(start[i]&(a if b else a^7),)+start[i+1:]
        else:
            i,j = touched
            a,d = masks
            tests.append((i,a,j,d^(7 if b else 0)))

    @cache
    def visit(remaining):
        if 0 in remaining:
            return 0,None
        domains = list(remaining)
        # Intersect the possible truth sets of each equality at both endpoints.
        # If still ambiguous at stabilization, split on the two common values.
        while True:
            before = tuple(domains)
            split = None
            for i,a,j,b in tests:
                zero = (domains[i]&(7^a)) and (domains[j]&(7^b))
                one = (domains[i]&a) and (domains[j]&b)
                if not (one or zero):
                    return 0,None
                if not one:
                    domains[i] &= 7^a
                    domains[j] &= 7^b
                elif not zero:
                    domains[i] &= a
                    domains[j] &= b
                elif split is None:
                    split = (i,a)
            if before==tuple(domains):
                break
        if split is None:
            ways = prod(d.bit_count() for d in domains)
            word = old
            for j,d in enumerate(domains):
                word |= states[j][(d&-d).bit_length()-1]<<(n+12*j)
            return ways,word
        i,a = split
        total,result = 0,None
        for q in (a,a^7):
            ds = tuple((d&q if j==i else d) for j,d in enumerate(domains))
            ways,w = visit(ds)
            if w is not None:
                result = w
            total += ways
        return total,result

    ways,word = visit(start)
    if word is not None:
        assert ref.spins.energy(word)==ref.spins.floor
        assert all((row&word).bit_count()%2==b for row,b in constraints)
    return ways,word,visit.cache_info().currsize


def matchings(bundles,pins,first,second,tap):
    owners = {u:j for j,(group,_) in enumerate(bundles) for u in group}
    for rows in (first,second):
        names = [v for pair,t in rows for v in pair]
        assert len(rows)==2234 and len(set(names))==2*len(rows)
        assert set(names).issubset(owners) and not set(tap)&set(names)
        assert pins.keys().isdisjoint(names+list(tap))
    delta = [(t,u,v,w) for ((u,v),t),((w,z),b) in zip(first,second,strict=True)
             if (u,v,t)!=(w,z,b)]
    assert all((v,t)==(z,b) for ((u,v),t),((w,z),b) in zip(first,second,strict=True))
    assert len(delta)==60 and {v for _,v,_,_ in delta}=={w for _,_,_,w in delta}
    swap = {i:j for _,i,_,j in delta}
    assert all(i!=j and swap[j]==i for i,j in swap.items())
    movement = Counter((owners[i],owners[w]) for _,i,_,w in delta)
    assert len(movement)==2 and set(movement.values())=={30}
    assert all(i!=j and movement[j,i]==30 for i,j in movement)
    assert len({owners[v] for _,i,v,w in delta})==2
    assert sum(t for _,t in first)==19
    print("signed swap",tap,movement,sum(t for _,t in first),flush=True)


def measure(ref,bundles,rows,tap):
    base = Projection(bundles,rows)
    assert not base.inconsistent
    print("projection",base.received,len(base.constraints),base.dimension,flush=True)
    arms = {}
    old = ref.spins.shore
    for b in range(2):
        pin = Projection(bundles,rows+((tap,b),))
        assert not pin.inconsistent and pin.dimension==base.dimension
        counts = [count(ref,x,pin.constraints) for x in (old,old^((1<<40)-1))]
        print("arm",b,[(n,k) for n,_,k in counts],flush=True)
        total = sum(n for n,_,_ in counts)
        for a in range(2):
            # A direct physical read on both named coordinates, independent of the XOR row.
            full = Projection(bundles,rows,((tap[0],a),(tap[1],a^b)))
            assert not full.inconsistent and full.dimension==base.dimension-1
            assert full.constraints==pin.constraints
        if total:
            sample, = (w for n,w,_ in counts if n)
            arms[b] = total,pin.extend(sample),sample
    return base,arms


def near_end(ref,bundles,first,second,tap,default,signature):
    """Restore each one of the thirty lanes separately. Demand the opposite difference."""
    differences = []
    for i,((u,v),q) in enumerate(first):
        if first[i]!=second[i]:
            differences.append(i)
    assert sorted(set(i//30 for i in differences))==[68,71]
    restored = []
    for k in range(30):
        x,y = differences[k],differences[k+30]
        assert y-x==90 and x==68*30+k
        a,b = first[x][0][0],first[y][0][0]
        assert (a,b)==(second[y][0][0],second[x][0][0])
        rows = tuple((first if j in (x,y) else second)[j] for j in range(len(first)))
        assert all(default[u]^default[v]==q for (u,v),q in rows)
        p = Projection(bundles,rows)
        assert not p.inconsistent and p.constraints==signature and p.dimension==19879
        for bit in (0,1):
            hostile = Projection(bundles,rows+((tap,bit),((a,b),bit^1)))
            assert not hostile.inconsistent
            for old in (ref.spins.shore,ref.spins.shore^((1<<40)-1)):
                assert count(ref,old,hostile.constraints)[0]==0
        restored.append((a,b))
    # Under any of the 30 partial matchings (or the full swap), the XOR of
    # the switched lane differences is zero at every compatible minimum.
    full_diff = tuple(v for pair in restored for v in pair)
    p = Projection(bundles,second+((full_diff,1),))
    if not p.inconsistent:
        for old in (ref.spins.shore,ref.spins.shore^((1<<40)-1)):
            assert count(ref,old,p.constraints)[0]==0
    # Restrict 29 differences independently on the second list. Every compatible
    # spin is retained at the zero pattern, hence also at every pattern by translation.
    free = Projection(bundles,second+tuple((pair,0) for pair in restored[:-1]))
    assert (free.received,len(free.constraints),free.dimension)==(2263,74,19851)
    assert not free.inconsistent
    assert sum(count(ref,x,free.constraints)[0]
               for x in (ref.spins.shore,ref.spins.shore^((1<<40)-1)))==764411904
    print("thirty single-lane reversions",len(restored),flush=True)


def logical(bundles,raw):
    return sum((b^parity(raw[u] for u in sites))<<i for i,(sites,b) in enumerate(bundles))


def complete(reader,raw,checks,tap,b):
    native = reader.native
    assert all(raw[u]^raw[v]==t for (u,v),t in checks) and raw[tap[0]]^raw[tap[1]]==b
    assert len(raw)==len(native.sites)
    named = sum((1^int(native.mapping[v]<0)^raw[abs(native.mapping[v])])<<i
                for i,v in enumerate(native.sites))
    cost,w = native.complete(named)
    assert w.items()>=raw.items()
    assert literal_loss(native.printed,w,set(w))==cost
    print("complete",b,len(w),cost,flush=True)
    return w


def compare(reader,ref,bundles,data,registered=False):
    printed,pins,first,second,tap,default = data
    assert tap==((1861788,1961922) if reader.native.decorated else (1399436,1421410))
    matchings(bundles,pins,first,second,tap)
    assert all(default[v]==b for v,b in pins.items())
    assert ref.spins.energy(logical(bundles,default))==ref.spins.floor
    assert all(default[a]^default[b]==t for (a,b),t in first+second)
    assert not (default[tap[0]]^default[tap[1]])
    answer = []
    for rows in (first,second,first+second):
        projection,arms = measure(ref,bundles,rows,tap)
        for b,(mass,raw,spin) in arms.items():
            assert logical(bundles,raw)==spin
            assert all(raw[x]^raw[y]==t for (x,y),t in rows)
            assert raw[tap[0]]^raw[tap[1]]==b
        answer.append((projection.received,len(projection.constraints),
                       projection.dimension,tuple(arms[b][0] if b in arms else 0 for b in range(2))))
        if rows is first:
            alternate = arms[1][1]
    print("all",answer,flush=True)
    g = 764411904
    assert answer==[(2234,74,19880,(g,2*g)),(2234,74,19880,(g,0)),(2264,75,19851,(g,0))]
    # Split the exchanged blocks partially. At every intermediate size the same names
    # are paired, but the two source bundles need not remain separate.
    left = [j for j in range(len(first)) if first[j]!=second[j]]
    assert len(left)==60
    partials = set()
    for k in range(1,30):
        changed = set(left[:k]+left[30:30+k])
        rows = tuple((second if j in changed else first)[j] for j in range(len(first)))
        assert len({u for pair,_ in rows for u in pair})==2*len(rows)
        p = Projection(bundles,rows)
        partials.add((len(p.constraints),p.dimension,p.constraints))
    print("intermediate",len(partials),flush=True)
    ((rank,nfree,signature),) = partials
    assert (rank,nfree)==(73,19879)
    projection,arms = measure(ref,bundles,rows,tap)
    assert [arms[b][0] for b in (0,1)]==[g,2*g]
    near_end(ref,bundles,first,second,tap,default,signature)
    full = complete(reader,default,first+second,tap,0)
    marked = complete(reader,pins|alternate,first,tap,1)
    if registered:
        summary = checked_repeated_words(reader.native,reader.fibers.pinned,1551,[full,marked])
        print("registered",summary,flush=True)
        assert summary[0]==4127940 and summary[2]==4127940*30*(25 if reader.native.decorated else 19)
        if not reader.native.decorated:
            assert summary==(4127940,1242601141,2352925800,(11733630,11716569))


def radius():
    # Units of g*2^19851 words. All 30 alternatives have 3*2^28 units each.
    m = 30
    cap = F(1,3*2**(m-2))
    buckets = {m-k:comb(m,k) for k in range(0,m+1,2)}
    assert sum(buckets.values())==2**(m-1)
    # The first unit of overlap per sampled word can contribute at most one.
    # Any further contribution is bounded by the common target density.
    bound = 1+cap*sum(max(0,r-1)*n for r,n in buckets.items())
    rest = 1-cap*sum(n for r,n in buckets.items() if r)
    assert 0<rest/m<F(2,3)
    fixed = cap*sum(comb(m-1,k) for k in range(0,m,2))
    assert fixed==F(1,3) and fixed+rest/m==bound/m
    distance = 1-bound/m
    assert distance==F(59,90)-F(1,90*(1<<28))
    print("common distribution radius",distance,flush=True)


if __name__=="__main__":
    import sys
    layout, = sys.argv[1:]
    assert layout in ("bare","decorated")
    radius()
    data = make(layout=="decorated")
    compare(*read(*data[:2]),data,registered=True)
