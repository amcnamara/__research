"""Finite controls for forest regions, boundary period costs, and private-spin loss."""

from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from random import Random


def basis(vectors):
    pivots = {}
    for vector in vectors:
        x = vector
        while x:
            i = x.bit_length()-1
            if i not in pivots:
                pivots[i] = x
                break
            x ^= pivots[i]
    return list(pivots.values())


def compact(word, positions):
    return sum((word >> v & 1) << j for j,v in enumerate(positions))


def sites(row):
    return tuple(abs(v)-1 for v in row)


def fails(row, word):
    vals = [(word >> (abs(v)-1) & 1) ^ (v < 0) for v in row]
    return vals[0] == vals[1] == vals[2]


def forest(rows):
    # Incidence forest includes the variables of all clauses in this region.
    parent = {}
    def root(a):
        while parent.setdefault(a,a) != a:
            parent[a] = parent[parent[a]]
            a = parent[a]
        return a
    for i,row in enumerate(rows):
        for v in sites(row):
            a,b = root(('c',i)),root(('v',v))
            if a == b:
                return False
            parent[a] = b
    return True


def connected(rows):
    sets = [set(sites(row)) for row in rows]
    seen = set(sets[0])
    for _ in sets:
        for s in sets:
            if seen & s:
                seen.update(s)
    return all(s <= seen for s in sets)


def all_partitions(n):
    def visit(i, groups):
        if i == n:
            yield tuple(tuple(g) for g in groups)
            return
        for g in groups:
            g.append(i)
            yield from visit(i+1, groups)
            g.pop()
        groups.append([i])
        yield from visit(i+1, groups)
        groups.pop()
    yield from visit(0, [])


def signed(scopes, rng):
    return [tuple(v*rng.choice((-1,1)) for v in row) for row in scopes]


def regional_table(rows, public, check_subtrees):
    used = sorted({v for row in rows for v in sites(row)})
    ordinals = {v:i for i,v in enumerate(used)}
    local = [tuple((ordinals[abs(v)-1]+1)*(1 if v>0 else -1) for v in row) for row in rows]
    public_pos = [ordinals[v] for v in public]
    valid = [w for w in range(1 << len(used)) if all(not fails(row,w) for row in local)]
    count = Counter(compact(w, public_pos) for w in valid)
    size = 1 << len(public)
    assert valid and len(basis(word ^ next(iter(count)) for word in count)) == len(public)
    table = [count[w] for w in range(size)]
    support = [v > 0 for v in table]
    def periods(data):
        return [p for p in range(size) if all(data[x] == data[x^p] for x in range(size))]
    sp, cp = periods(support), periods(table)
    assert set(cp) <= set(sp)
    if check_subtrees:
        for mask in range(1, 1 << len(local)):
            subset = [c for j,c in enumerate(local) if mask >> j & 1]
            if not connected(subset):
                continue
            coords = sorted({v for row in subset for v in sites(row)})
            predicted = {compact(w,coords) for w in range(1 << len(used))
                         if all(not fails(c,w) for c in subset)}
            assert predicted == {compact(w,coords) for w in valid}

    single = defaultdict(list)
    all_public = []
    for row in rows:
        private = set(sites(row)) - set(public)
        if not private:
            all_public.append(sites(row))
        elif len(private) == 1:
            p, = private
            single[p].append(tuple(v for v in sites(row) if v != p))
    forced = []
    for group in all_public:
        positions = [public.index(v) for v in group]
        assert len({compact(w,positions) for w in count}) == 6
        forced.append(group)
    for groups in single.values():
        for a,b in combinations(groups, 2):
            quad = [public.index(v) for v in a+b]
            assert len(set(quad)) == 4
            holes = set(range(16)) - {compact(w,quad) for w in count}
            h,k = holes
            assert h ^ k == 15
            forced.append(a+b)
    for group in forced:
        mask = sum(1 << public.index(v) for v in group)
        assert all((p & mask) in (0,mask) for p in sp)
    eligible = all_public + [row for groups in single.values() if len(groups) >= 2 for row in groups]
    edge_rows = [(1 << public.index(row[0])) ^ (1 << public.index(row[1])) for row in eligible]
    return basis(sp),basis(cp),edge_rows


def partition_controls(rows, partitions, subtree=False):
    occurrences = Counter(v for row in rows for v in sites(row))
    @lru_cache(None)
    def group_info(group):
        local = [rows[i] for i in group]
        if not forest(local):
            return None
        counts = Counter(v for row in local for v in sites(row))
        public = sorted(v for v,d in counts.items() if d != occurrences[v])
        return public,*regional_table(local, public, subtree)
    seen = informative = 0
    worst = 0
    for partition in partitions:
        info = [group_info(group) for group in partition]
        if any(item is None for item in info):
            continue
        off = 0
        copy = defaultdict(int)
        sp,cp,chosen = [],[],[]
        for public,s,c,edge in info:
            for j,v in enumerate(public):
                copy[v] |= 1 << (off+j)
            sp.extend(x << off for x in s)
            cp.extend(x << off for x in c)
            chosen.extend(x << off for x in edge)
            off += len(public)
        r_s = off - len(basis([*sp,*copy.values()]))
        r_c = off - len(basis([*cp,*copy.values()]))
        lb = len(basis(chosen)) - len(copy)
        assert 0 <= r_s <= r_c and r_s >= lb
        seen += 1
        informative += lb > 0
        worst = max(worst, lb)
    return seen,informative,worst


def affine_plane():
    q = 3
    site = lambda x,y: 1+x*q+y
    return [tuple(site(x,(a*x+b)%q) for x in range(q)) for a in range(q) for b in range(q)] + [
        tuple(site(x,y) for y in range(q)) for x in range(q)]


def quadratic_control(rows, public):
    # Only public bit positions enter this quadratic; all private positions are
    # integrated directly by enumeration on the same regional fixture below.
    used = sorted({v for row in rows for v in sites(row)})
    private = sorted(set(used)-set(public))
    good, terms = [],Counter()
    fields = defaultdict(Counter)
    multi = single = 0
    for row in rows:
        inside = [v for v in row if abs(v)-1 not in public]
        if len(inside) >= 2:
            multi += 1
            continue
        good.append(row)
        ext = [v for v in row if abs(v)-1 in public]
        for a,b in combinations(ext,2):
            terms[tuple(sorted((abs(a)-1,abs(b)-1)))] += 1 if a*b>0 else -1
        if inside:
            p, = inside
            single += 1
            for a in ext:
                fields[abs(p)-1][abs(a)-1] += 1 if p*a>0 else -1
    assert multi and single and len(rows) > multi+single
    costs, bounds = [],[]
    ts = {p: Fraction(3 + j,2) for j,p in enumerate(sorted(fields))}
    private_words = [sum(((x >> j) & 1) << v for j,v in enumerate(private))
                     for x in range(1 << len(private))]
    for x in range(1 << len(public)):
        b = {v: 1-2*((x >> j)&1) for j,v in enumerate(public)}
        word = sum(((x >> j)&1) << v for j,v in enumerate(public))
        quad = len(good) + sum(j*b[u]*b[v] for (u,v),j in terms.items())
        h = {p:sum(a*b[v] for v,a in col.items()) for p,col in fields.items()}
        exact = quad-sum(map(abs,h.values()))
        lower = quad-sum((f*f/ts[p]+ts[p])/2 for p,f in h.items())
        actual = min(sum(fails(r, word | y) for r in good) for y in private_words)
        full = min(sum(fails(r, word | y) for r in rows) for y in private_words)
        assert lower <= exact == 4*actual <= 4*full
        costs.append(full)
        bounds.append(lower)
    expected = len(good) - sum((sum(a*a for a in col.values())/ts[p]+ts[p])/2
                               for p,col in fields.items())
    assert sum(bounds) / len(bounds) == expected
    means = {v: Fraction(1 if j % 2 else -1, 2) for j,v in enumerate(public)}
    biased = len(good) + sum(j*means[u]*means[v] for (u,v),j in terms.items())
    for p,col in fields.items():
        second = sum(a*means[v] for v,a in col.items())**2
        second += sum(a*a*(1-means[v]**2) for v,a in col.items())
        biased -= (second/ts[p]+ts[p])/2
    # Multiply each site probability by four, leaving integer word weights.
    masses = []
    for w in range(1 << len(public)):
        mass = 1
        for j,v in enumerate(public):
            mass *= 3 if (1-2*((w>>j)&1))*means[v] > 0 else 1
        masses.append(mass)
    assert sum(masses) == 4**len(public)
    assert sum(a*b for a,b in zip(masses,bounds))/sum(masses) == biased
    # Distinct nonzero linear characters of a small uniform seed are pairwise independent.
    n = len(public)
    seeds = 1 << n.bit_length()
    words = [sum((((i+1)&seed).bit_count()%2) << i for i in range(n)) for seed in range(seeds)]
    for i,j in combinations(range(n),2):
        assert len({compact(w,(i,j)) for w in words}) == 4
    assert sum(bounds[w] for w in words)/len(words) == expected
    assert Fraction(4*sum(costs[w] for w in words),len(words)) >= expected
    return len(costs),len(words)


def contracted_holes(rows):
    """Return the leaf scope and both excluded words of an eligible row tree."""
    incidence = defaultdict(list)
    for i,row in enumerate(rows):
        for literal in row:
            incidence[abs(literal)-1].append((i, literal < 0))
    if any(len(ends)>2 for ends in incidence.values()) or not connected(rows):
        return None
    adj = [[] for _ in rows]
    for ends in incidence.values():
        if len(ends) == 2:
            (i,neg_i),(j,neg_j) = ends
            switch = neg_i == neg_j
            adj[i].append((j,switch))
            adj[j].append((i,switch))
    flip = {0:False}
    order = [0]
    for i in order:
        for j,switch in adj[i]:
            if j not in flip:
                flip[j] = flip[i] ^ switch
                order.append(j)
            assert flip[j] == flip[i] ^ switch
    mask = negative = 0
    for v,ends in incidence.items():
        if len(ends) == 1:
            (i,neg), = ends
            mask |= 1 << v
            negative |= int(neg ^ flip[i]) << v
    assert mask.bit_count() == len(rows)+2
    return mask,negative


def low_arity_controls(rng):
    forests = [
        [(1,2,3),(1,4,5),(1,6,7)],                         # branching site 1
        [(1,2,3),(1,4,5),(2,6,7),(3,8,9)],                 # branching clause
        [(1,2,3),(1,4,5),(1,6,7),(5,8,9)],                 # branching site with tail
        [(1,2,3),(3,4,5),(6,7,8)],                         # two components
    ]
    checked = rejected = wide_only = branching_pin = widest = 0
    for scopes in forests:
        rows = signed(scopes,rng)
        assert forest(rows)
        n = max(abs(v) for row in rows for v in row)
        models = [w for w in range(1 << n) if all(not fails(row,w) for row in rows)]
        holes = [hole for size in range(1,len(rows)+1) for part in combinations(rows,size)
                 if (hole := contracted_holes(part)) is not None]
        widest = max(widest, max(mask.bit_count() for mask,_ in holes))
        branching = {v for v,count in Counter(v for row in rows for v in sites(row)).items() if count>2}
        for pinmask in range(1 << n):
            if pinmask.bit_count() > 6:
                continue
            projection = {w & pinmask for w in models}
            active = [(m,a) for m,a in holes if m & pinmask == m]
            w = pinmask
            while True:
                failed = [m.bit_count() for m,a in active if w&m in (a,m^a)]
                assert (w in projection) == (not failed)
                checked += 1
                rejected += bool(failed)
                wide_only += bool(failed) and min(failed) >= 4
                branching_pin += bool(failed) and any(pinmask >> v & 1 for v in branching)
                if w == 0:
                    break
                w = (w-1) & pinmask
    assert 0 < rejected < checked and wide_only and branching_pin and widest >= 4
    return checked, rejected, wide_only, widest


def main():
    rng = Random(1117)
    # The Fano incidence graph has girth six. Every eligible set partition is tested.
    fano = [tuple(1+(i+j)%7 for j in (0,1,3)) for i in range(7)]
    assert len({tuple(sorted(e)) for s in fano for e in combinations(s,2)}) == 21
    partitions = list(all_partitions(7))
    assert len(partitions) == 877
    fcount = sum(partition_controls(signed(fano, rng), partitions, subtree=True)[0]
                 for _ in range(3))
    # All-singleton and pencil regions in the cyclically coupled affine-plane example.
    plane = affine_plane()
    choices = [tuple((j,) for j in range(12))]
    for site in range(1,10):
        pencil = tuple(i for i,c in enumerate(plane) if site in c)
        choices += [(pencil,*((j,) for j in range(12) if j not in pencil))]
    info = [partition_controls(signed(plane,rng),choices) for _ in range(6)]
    assert all(n == 10 and pos > 0 and k >= 3 for n,pos,k in info)
    # One region has a two-private row; one pivot has only one single-private
    # row, the other has two. Both regions share exactly these nine public sites.
    pub = list(range(9))
    local = [(10,11,1),(10,2,3),(11,4,5),(11,6,7),(1,8,9)]
    other = [tuple((v%9+1 if v<=9 else v+2) for v in row) for row in local]
    assert forest(local) and connected(local) and forest(other)
    combined = signed(local+other,rng)
    seen,_,_ = partition_controls(combined, [(tuple(range(5)),tuple(range(5,10)))], subtree=True)
    assert seen == 1
    total = sum(quadratic_control(signed(local,rng),pub)[0] for _ in range(8))
    print(f"{fcount} signed forest partitions from all {len(partitions)} Fano partitions, "
          f"{sum(n for n,_,_ in info)} affine-plane layouts, selected-edge lower bound up to {info[0][2]}")
    print(f"mixed-private cyclic wiring checked, {total} exact quadratic bounds, "
          "eight biased-product means and eight pairwise-independent 16-seed means")
    checked,rejected,wide_only,widest = low_arity_controls(rng)
    print(f"{checked} partial signed pins; {rejected} infeasible, {wide_only} needing a merged row, "
          f"largest contracted width {widest}")


if __name__ == '__main__':
    main()
