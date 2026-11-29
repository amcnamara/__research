"""Check local Horn inheritance, deleted-site prices and the signed conflict-volume obstruction."""

from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import prod
from random import Random

from check_pivot_words_from_signed_minimal_conflict_volumes import paths, printed_volume_family
from pivot_words_from_signed_minimal_conflict_volumes import minimal_conflicts
from pricing_the_true_horn_hulls_of_compact_pivot_tables import OrientedHull
from small_components_of_the_balanced_exterior import ExteriorComponents


def normalized_volumes(events, pivots, base, erased=()):
    """Return both named signed loads per shortest incident core on the remaining sites."""
    removed = set(erased)
    load = Counter()
    size = {}
    for core in events:
        if any(abs(v) in removed for v in core):
            continue
        weight = base**len(core)
        for v in core:
            load[v] += weight
            size[v] = min(size.get(v,len(core)),len(core))
    return {v:load[v]/size[v] if v in size else Q() for p in pivots for v in (p,-p)}


def all_hull_primes():
    rng = Random(30393)
    checked = certificates = extracted = 0
    for _ in range(4):
        pairs = paths()
        rng.shuffle(pairs)
        rows = [(i if rng.randrange(2) else -i, a,b) for i,(a,b) in enumerate(pairs,1)]
        scopes = 1<<len(rows)
        cores = minimal_conflicts(tuple(range(1,8)),rows,9)
        costs_by_active = [len(rows)]*scopes
        failures = []
        for y in product((0,1),repeat=7):
            f = sum(all(y[abs(v)-1]==int(v<0) for v in pair)<<i for i,pair in enumerate(pairs))
            failures.append(f)
        for act in range(scopes):
            costs_by_active[act] = min((f&act).bit_count() for f in failures)
        positive = sum((p>0)<<i for i,(p,_,_) in enumerate(rows))
        costs = [costs_by_active[word^positive] for word in range(scopes)]
        cart = [(sum(1<<(abs(v)-1) for v in core),core) for core in cores]
        for gauge in range(scopes):
            false = gauge^positive
            hull = OrientedHull(costs,gauge)
            protected = [mask for mask,_ in cart if (mask&false).bit_count()<=1]
            for oriented,meet in enumerate(hull.common):
                if oriented==meet:
                    act = oriented^false
                    assert all(mask&act != mask for mask in protected)
                    checked += 1
            # Deleting original rows at designated pivots cannot introduce new minimal conflicts.
            if gauge%7==0:
                erased = rng.randrange(scopes)
                for word in range(scopes):
                    if hull.common[word^gauge] != word^gauge:
                        continue
                    active = word^positive
                    kept = active&~erased
                    assert costs[word] <= costs_by_active[kept] + (active&erased).bit_count()
                    assert all(mask&kept != mask or (mask&false).bit_count()>=2 for mask,_ in cart)
                    certificates += 1
            extracted += sum((mask&false).bit_count()>=2 for mask,_ in cart)
    return checked,certificates,extracted


def signed_charges():
    rng = Random(9449)
    model = ExteriorComponents(printed_volume_family(2,False))
    events = tuple(core for c,sites in model.sites.items()
                   for core in minimal_conflicts(sites,model.by_component[c],12))
    names = sorted(model.pivots)
    checked = guarded = 0
    for _ in range(180):
        # Vary multiplicities and retain the actual signed literal frames of the measured cores.
        weighted = [r for r in events for _ in range(rng.randrange(1,16))]
        base = rng.choice((Q(1,2),Q(1,4),Q(1,32),Q(1,4096)))
        thin = base/rng.choice((3,8,16))
        erased = {v for v in names if rng.randrange(6)==0}
        full = normalized_volumes(weighted,names,base)
        kept = normalized_volumes(weighted,names,base,erased)
        assert all(kept[v]<=full[v] for v in full)
        low = {p:(p if full[p]<=full[-p] else -p) for p in names}
        safe = [r for r in weighted if not any(abs(v) in erased for v in r)]
        bad = [r for r in safe if sum(v==low[abs(v)] for v in r)>=2]
        total = sum(kept[low[p]] for p in names if p not in erased)
        rent = sum(base**len(r)*sum(v==low[abs(v)] for v in r)/len(r) for r in safe)
        assert rent<=total
        if bad:
            largest = max(Q(len(r),2)*(thin/base)**len(r) for r in bad)
            assert sum(thin**len(r) for r in bad)<=largest*total
            guarded += len(bad)
        checked += len(safe)
    assert guarded
    return checked,guarded


def original_constants():
    eta = Q(1,2**25)
    lower = Q(1134553607,10485760000)
    base = Q(1,4096)
    for r in (Q(1,16), Q(1,2),Q(1,4)):
        # (j+1)r/j <= 7r/6 <= 1 for all j>=6.
        assert 7*r<=6
    t = base/16
    cap = Q(126)
    upper = (40*eta*Q(7,10)+cap/30*3*(t/base)**6/(1-t**6))/t
    assert upper<Q(104,1000) and lower-upper>Q(429,100000)
    # At k>=40, t=base/2 proves a ten percent exceptional-pivot bound.
    t = base/2
    large = (40*eta*Q(7,10)+cap/30*20*(t/base)**40/(1-t**40))/t
    assert lower-large>Q(1,10)
    bounds = []
    for base,gap in ((Q(1,4096),Q(668,10000)),(Q(1,8192),Q(255,10000)),(Q(1,10000),Q(7,1000))):
        t = base/10
        priced = (40*eta*Q(7,10)+Q(15,60)*Q(7,10)*(t/base)**6/(1-t**6))/t
        assert lower-priced>gap
        bounds.append(float(priced))
    return float(lower),float(upper),float(large),bounds


def bipartite_cover():
    laws = []
    for sizes in (2,3):
        for probabilities in product((Q(1,4),Q(1,2),Q(2,3)),repeat=sizes):
            words = {w:prod(p if b else 1-p for b,p in zip(w,probabilities))
                     for w in product((0,1),repeat=sizes)}
            laws.append((words,1-words[(0,)*sizes]))
    pairs = atoms = 0
    for a,alpha in laws:
        for b,beta in laws:
            if alpha+beta<1:
                continue
            left = Counter()
            right = Counter()
            for x,px in a.items():
                for y,py in b.items():
                    ux,uy = any(x),any(y)
                    cell = {(True,True):alpha+beta-1,(True,False):1-beta,
                            (False,True):1-alpha,(False,False):0}[ux,uy]
                    mass = cell*px*py/((alpha if ux else 1-alpha)*(beta if uy else 1-beta))
                    left[x] += mass
                    right[y] += mass
                    assert mass>=0 and (ux or uy or mass==0)
                    atoms += 1
            assert left==a and right==b
            pairs += 1
    return pairs,atoms


def printed_bicliques():
    model = ExteriorComponents(printed_volume_family(4,False))
    sides = {}
    for c,sites in model.sites.items():
        events = minimal_conflicts(sites,model.by_component[c],12)
        for core in events:
            for v in core:
                sides.setdefault(v,{}).setdefault(c,[]).append(core)
    comparisons = pairs = 0
    for p in model.pivots:
        for a in sides[p].values():
            for b in sides[-p].values():
                items = [(0,r) for r in a]+[(1,r) for r in b]
                assert len({r for _,r in items})==len(items)
                for i,(x,r) in enumerate(items):
                    for y,s in items[:i]:
                        assert any(-v in s for v in r) == (x!=y)
                        comparisons += 1
                pairs += 1
    return pairs,comparisons


if __name__=="__main__":
    print("all signed hull members, explicit erasures, and non-Horn core counts",all_hull_primes(),flush=True)
    print("signed shorter-core charges and surviving non-Horn occurrences",signed_charges(),flush=True)
    print("unchanged hard floor and the full-width and growing-width bounds",original_constants(),flush=True)
    print("abstract bipartite covers with exact product marginals on both sides",bipartite_cover(),flush=True)
    print("induced two-component conflict subgraphs and signed edges",printed_bicliques(),flush=True)
