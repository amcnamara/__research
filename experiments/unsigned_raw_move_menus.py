"""Check balanced signed gauges against menus of global raw-word moves."""

from collections import Counter, defaultdict, deque
from fractions import Fraction
from itertools import product
from random import Random

from sampler_local_views import bit, clause_fails, mgg_edges, signed_clauses


def graph_matchings(side):
    half = side**2
    forwards = [[] for _ in range(4)]
    for x,y in product(range(side),repeat=2):
        images = ((x+2*y,y), (x+2*y+1,y), (x,y+2*x), (x,y+2*x+1))
        for permutation,(a,b) in zip(forwards,images):
            permutation.append((a%side)*side+b%side)
    permutations = list(forwards)
    for perm in forwards:
        inverse = [0]*half
        for u,v in enumerate(perm):
            inverse[v] = u
        permutations.append(inverse)
    permutations.append(list(range(half)))
    matchings = [tuple((u,half+v) for u,v in enumerate(p)) for p in permutations]
    assert all(sorted(p)==list(range(half)) for p in permutations)
    old = Counter()
    degree = Counter()
    for u,v in mgg_edges(side):
        old[u,half+v] += 1
        old[v,half+u] += 1
        degree.update((u,v))
    for u in range(half):
        old[u,half+u] += 9-degree[u]
    assert old == Counter(edge for match in matchings for edge in match)
    return matchings


def loss(word, matching):
    return sum(bit(word,u)^bit(word,v) for u,v in matching)


def failures(hidden, word, matchings):
    return sum(loss(hidden^word,m) for m in matchings)


def matching_law(matching, word, prefix):
    """Integer masses on (total gauge weight, matching violations) after fixing a prefix."""
    half = len(matching)
    def choices(i):
        if i<len(prefix):
            return [(prefix[i],1)]
        return [(0,3),(1,1)] if i<half else [(0,1),(1,3)]

    law = {(0,0): 1}
    for u,v in matching:
        increments = Counter()
        for (x,wx),(y,wy) in product(choices(u),choices(v)):
            increments[x+y,x^y^bit(word,u)^bit(word,v)] += wx*wy
        after = defaultdict(int)
        for (weight,violations),mass in law.items():
            for (dw,dv),factor in increments.items():
                if weight+dw <= half:
                    after[weight+dw,violations+dv] += factor*mass
        law = after
    return [law.get((half,j),0) for j in range(half+1)]


def conditional_bad(matchings, menu, prefix):
    half = len(matchings[0])
    bad = 0
    normalizer = None
    for matching in matchings:
        for word, numerator, denominator in [(0,7,12)]+[(word,1,9) for word in menu]:
            row = matching_law(matching,word,prefix)
            if normalizer is None:
                normalizer = sum(row)
            assert sum(row) == normalizer
            bad += sum(value for j,value in enumerate(row) if denominator*j < numerator*half)
    return Fraction(bad,normalizer) if normalizer else None


def derandomize(matchings, menu):
    n = 2*len(matchings[0])
    prefix = []
    previous = conditional_bad(matchings,menu,prefix)
    for _ in range(n):
        children = [(conditional_bad(matchings,menu,prefix+[b]),b) for b in (0,1)]
        score, b = min((s,b) for s,b in children if s is not None)
        assert score <= previous
        prefix.append(b)
        previous = score
    return sum(v<<i for i,v in enumerate(prefix)), previous


def small_controls():
    matchings = graph_matchings(2)
    edges = [e for matching in matchings for e in matching]
    half, n = 4, 8
    balanced = [h for h in range(1<<n) if h.bit_count()==half]
    atoms = 0
    for h in balanced:
        clauses = tuple(signed_clauses(edges,h))
        for word in range(1<<n):
            assert failures(h,word,matchings)==sum(clause_fails(word,c) for c in clauses)
            atoms += 1
    rows = 0
    for prefix in ((), (0,), (1,0), (1,1,0,1), (0,0,0,0,1,0)):
        for word in (0, 0x35, 0xf0):
            for matching in matchings:
                direct = [0]*(half+1)
                for h in balanced:
                    if any(bit(h,i)!=v for i,v in enumerate(prefix)):
                        continue
                    default_sites = sum(bit(h,i)==int(i>=half) for i in range(len(prefix),n))
                    direct[loss(h^word,matching)] += 3**default_sites
                assert matching_law(matching,word,prefix)==direct
                rows += 1
    tiny_menu = [0,1,3,(1<<9)-1]
    tiny = graph_matchings(3)
    small_h, small_score = derandomize(tiny,tiny_menu)
    assert conditional_bad(tiny,tiny_menu,[])>1 and small_score==1
    assert small_h.bit_count()==9 and failures(small_h,0,tiny)==65
    assert min(failures(small_h,a,tiny) for a in tiny_menu)==16
    menu = [0,1,3,(1<<16)-1]
    medium = graph_matchings(4)
    h, score = derandomize(medium,menu)
    assert h.bit_count()==16 and score==0
    assert 8*failures(h,0,medium)>=21*32
    assert all(2*failures(h,a,medium)>=32 for a in menu)
    return atoms, rows, h


def constants():
    assert 23**36 * 2**17 < 32**36
    assert 2*9**288*25**168 < 10**288*21**168
    assert 64**64 < 2**8 * 63**63
    assert 96**96 < 2**9 * 95**95
    assert Fraction(1)+Fraction(11,16)-3 == -Fraction(21,16)
    assert 1+Fraction(11,16)+11-95*Fraction(7,32) == -Fraction(259,32)
    assert 1+Fraction(11,16)+11-Fraction(95,2) == -Fraction(557,16)
    assert Fraction(96,64)-Fraction(11,16)-Fraction(1,8)>Fraction(2,3)
    assert 1-Fraction(11,16)-Fraction(3,32)>Fraction(1,5)
    n=2*128**2
    assert 9*(n//2+1)*(Fraction(1,2**(n//72))+Fraction(1,2**(n//576)))<1


def reachable_control():
    rng = Random(48179)
    matchings = graph_matchings(8)
    half, n = 64,128
    layer = ((1<<half)-1) << half
    menu = [1<<i for i in range(6)]+[layer, (1<<n)-1, rng.getrandbits(n), rng.getrandbits(n)]
    for tries in range(1,2001):
        noise = sum(1<<i for i in rng.sample(range(half),half//4))
        noise |= sum(1<<(i+half) for i in rng.sample(range(half),half//4))
        hidden = layer^noise
        good_start = all(12*loss(hidden,m)>=7*half for m in matchings)
        if good_start and all(9*loss(hidden^a,m)>=half for m in matchings for a in menu):
            break
    else:
        raise AssertionError("no certified signing in finite control")
    assert hidden.bit_count()==half
    interior = {0}
    queue = deque([0])
    exits = set()
    while queue:
        x = queue.popleft()
        assert failures(hidden,x,matchings)>9*n//4
        for a in menu:
            y = x^a
            if 32*y.bit_count()>=n:
                assert 32*failures(hidden,y,matchings)>=7*n
                exits.add(y)
            elif y not in interior:
                interior.add(y)
                queue.append(y)
    assert max(w.bit_count() for w in interior)==3
    # The allowed transitions in this control depend on the current word,
    # with the lists fixed without consulting the constructed hidden gauge.
    independent = Random(63703)
    endpoint_set = set()
    for x in [0]+[1<<i for i in range(n)]:
        endpoints = [x^(1<<i) for i in range(4)] + [independent.getrandbits(n) for _ in range(6)]
        endpoint_set.update(endpoints)
    assert all(failures(hidden,y,matchings)>=n//2 for y in endpoint_set)
    return tries,len(interior),len(exits),len(endpoint_set)


if __name__=="__main__":
    constants()
    words,rows,gauge = small_controls()
    tries,inside,exits,endpoints = reachable_control()
    print(f"Verified {words:,} literal signed-formula losses and {rows} exact conditional matching laws.")
    print(f"The 18-site control left one bad matching; the 32-site construction produced "
          f"balanced gauge {gauge} with zero bad events.")
    print(f"On 128 sites the certified signing took {tries} trial(s); all {inside} reachable passive words "
          f"and {exits} distinct first-exit words satisfy the respective loss bounds.")
    print(f"Checked all {endpoints:,} unsigned state-dependent endpoints from the second passive ball.")
    print("Chernoff, entropy and fixed-strength shell exponents verified by exact arithmetic.")
