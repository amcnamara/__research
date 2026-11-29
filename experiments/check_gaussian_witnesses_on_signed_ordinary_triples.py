"""Independent finite controls for signed tree correlations, integer seeds and physical words."""

from collections import Counter, defaultdict, deque
from decimal import Decimal, localcontext
from fractions import Fraction as F
from itertools import combinations, product
from math import isqrt
from random import Random

from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import transformed, literal_score
from gaussian_witnesses_on_signed_ordinary_triples import (
    SignedShellFilter, acceptance_floor, lift_named_word, loss, normal_midpoint,
    passing_printed_word, shell_ratio,
)


def sqrt_bounds(n):
    scale = 10**24
    a = isqrt(n*scale**2)
    return F(a,scale), F(a+1,scale)


def atan_small(x):
    terms = [(-1)**j * x**(2*j+1)/(2*j+1) for j in range(24)]
    return sum(terms), sum(terms[:-1])


def asin_small(x):
    term = x
    result = 0
    for j in range(26):
        result += term
        term *= x*x*F((2*j+1)**2, 2*(j+1)*(2*j+3))
    return result, result + term/(1-x*x)


def price(degree, radius):
    pi5, pi239 = atan_small(F(1,5)), atan_small(F(1,239))
    pi = (16*pi5[0]-4*pi239[1], 16*pi5[1]-4*pi239[0])
    if radius == 1:
        low = high = F(15,64+2*degree)
    else:
        ratio = 1 if radius is None else shell_ratio(radius)
        low, high = [(2*x*ratio-1)/(2*degree) for x in sqrt_bounds(2*degree-2)]
    return F(1,8)-3*asin_small(high)[1]/(4*pi[0]), F(1,8)-3*asin_small(low)[0]/(4*pi[1])


def endpoint_checks():
    places = 10**9
    observed = []
    for degree, radius in [(25,1),(64,64),(108,64),(108,None),(109,None)]:
        lo, hi = price(degree, radius)
        assert int(lo*places) == int(hi*places)
        observed.append(int(lo*places))
    assert observed == [93496486,84854372,93717443,93678853,93817191]
    for d in range(3,109):
        _, high = price(d,1 if d<=25 else 64)
        assert high + F(1,2**31) + F(1,2**16) < F(3,32) * (1-F(1,6000))
    # Sum the actual edge-rooted third-branch counts, independent of tridiagonal multiplication.
    comparisons = 0
    with localcontext() as ctx:
        ctx.prec = 90
        for d,r in product((3,4,5,25,64,108,109),(1,2,3,4,9,24,64)):
            b = 2*(d-1)
            a = [Decimal(8),Decimal(-1),Decimal(0)] if r==1 else (
                [Decimal(0)] + [(-1)**j*j*(r+1-j)*Decimal(b**(r-j)).sqrt()
                                for j in range(1,r+1)] + [Decimal(0)])
            edge = sum(b**h*(2*x*y+y*y) for h,(x,y) in enumerate(zip(a,a[1:])))
            norm = sum(b**h*(x*x+2*y*y) for h,(x,y) in enumerate(zip(a,a[1:])))
            ratio = shell_ratio(r)
            target = -Decimal(15)/(64+2*d) if r==1 else (
                1-2*Decimal(b).sqrt()*ratio.numerator/ratio.denominator)/(2*d)
            assert abs(edge/norm-target) < Decimal('1e-78')
            comparisons += 1
    return observed, comparisons


def integer_normal_checks(rng):
    controls = 0
    with localcontext() as ctx:
        ctx.prec = 130
        for bits in (3,4,7,12,32,66,99):
            scale = 1 << bits
            tail = 1 << isqrt(2*(bits+3)).bit_length()
            trials = list(range(1,2*tail*scale,2)) if bits < 8 else [
                1+2*rng.randrange(tail*scale) for _ in range(128)]
            for odd in trials:
                exact = (-(Decimal(odd)/(2*scale))**2/2).exp()*scale
                below = acceptance_floor(odd,bits,tail)
                assert 0 <= below <= exact < below+2
                controls += 1
    class AlwaysTail:
        def getrandbits(self,bits):
            return (1<<bits)-1
    assert normal_midpoint(AlwaysTail(),6)==0
    draws = [normal_midpoint(rng,64)/2**65 for _ in range(16384)]
    assert abs(sum(draws)/len(draws)) < .04
    assert .94 < sum(x*x for x in draws)/len(draws) < 1.06
    return controls, len(draws)


def pad_explicitly(rows, degree, radius):
    result = list(rows)
    occurrences = Counter(abs(v) for row in rows for v in row)
    frontier = list(occurrences)
    next_name = max(frontier)+1
    for _ in range(radius):
        children = []
        for v in frontier:
            for _ in range(degree-occurrences[v]):
                a,b = next_name,next_name+1
                next_name += 2
                result.append((v,a,b))
                children.extend((a,b))
                occurrences[a] = occurrences[b] = 1
        frontier = children
    return tuple(result)


def inner(a,b):
    return sum(value*b.get(key,0) for key,value in a.items())


def correlations(rows, vectors):
    for row in rows:
        for v,w in combinations(row,2):
            a,b = vectors[abs(v)],vectors[abs(w)]
            value = inner(a,b)
            yield (value if (v>0)==(w>0) else -value), inner(a,a)*inner(b,b)


def compression_controls(rng):
    rows = ((-1,2,-3),(2,4,5),(-3,6,7))
    comparisons = switches = 0
    for d,r in product((3,4),(1,2,3)):
        expanded = SignedShellFilter(pad_explicitly(rows,d,r),d,r)
        compressed = SignedShellFilter(rows,d,r)
        small = {v: compressed.coefficients(v) for v in compressed.names}
        full = {v: expanded.coefficients(v) for v in compressed.names}
        assert all(h==0 for a in full.values() for _,h in a)
        if r==1:
            edge = F(-15,64+2*d)
        else:
            lo,hi = sqrt_bounds(2*d-2)
            edge = (1-(lo+hi)*shell_ratio(r))/(2*d)
        for vc in (small,full):
            for value,norm2 in correlations(rows,vc):
                assert value < 0
                assert (edge+F(1,10**10))**2 * norm2 < value*value < (edge-F(1,10**10))**2 * norm2
                comparisons += 1
        for u,v in product(compressed.names,repeat=2):
            assert abs(inner(small[u],small[v])-inner(full[u],full[v]))*10**10 < inner(full[u],full[u])
            comparisons += 1
    for mask in range(1<<9):
        signed = tuple(tuple((-1)**(mask>>(3*i+j)&1)*v for j,v in enumerate(row))
                       for i,row in enumerate(rows))
        model = SignedShellFilter(signed,4,2)
        for value,norm2 in correlations(signed,{v:model.coefficients(v) for v in model.names}):
            assert value < 0 and 0 < value*value < norm2
            switches += 1
        site_switch = {v: rng.choice((-1,1)) for v in model.names}
        changed = [tuple(site_switch[abs(a)]*a for a in row) for row in signed]
        other = SignedShellFilter(changed,4,2)
        for v in model.names:
            expected = {key:site_switch[v]*site_switch[key[0]]*n
                        for key,n in model.coefficients(v).items()}
            assert expected == other.coefficients(v)
            switches += 1
    return comparisons,switches


def regular_rows(size, degree, rng):
    steps = [1<<j for j in range(degree)]
    assert size%2 and size>4*max(steps)
    return tuple(tuple(a*rng.choice((-1,1)) for a in
                       (1+i,1+size+(i+d)%size,1+2*size+(i+2*d)%size))
                 for i in range(size) for d in steps)


def cyclic_balls(rows, radius):
    adjacency = defaultdict(list)
    for i,row in enumerate(rows,1):
        for name in map(abs,row):
            adjacency[-i].append(name)
            adjacency[name].append(-i)
    total = 0
    for i in range(1,len(rows)+1):
        seen = {-i}
        boundary = {-i}
        for _ in range(radius):
            boundary = {v for u in boundary for v in adjacency[u]} - seen
            seen.update(boundary)
        twice_edges = sum(v in seen for u in seen for v in adjacency[u])
        total += twice_edges >= 2*len(seen)
    return total


def mixed_short_cycles(rng):
    rows = [tuple(sign*(j+1) for j,sign in enumerate(choice)) for choice in product((-1,1),repeat=3)]
    tail = 1
    for i in range(1024):
        a,b = 4+2*i,5+2*i
        rows.append(tuple(x*rng.choice((-1,1)) for x in (tail,a,b)))
        tail = b
    model = SignedShellFilter(rows)
    bad = cyclic_balls(rows,3)
    assert model.degree==9 and 8<=bad<=12
    _,good = price(model.degree,1)
    upper = good+(F(1,2)-good)*F(bad,len(rows))+F(1,2**31)
    assert upper < F(3,32)
    word = model.passing(rng,64)
    assert word is not None and 32*literal_score(rows,word)<3*len(rows)
    return bad,len(rows),literal_score(rows,word)


def passing_controls(rng):
    stats = []
    pairs = printed_checks = 0
    for n,d in ((19,3),(37,4),(67,5),(131,6),(521,8)):
        rows = regular_rows(n,d,rng)
        model = SignedShellFilter(rows)
        assert all(val==0 for val in model.deficit.values()) and len(model.paths[1])==1+2*d
        visited = {1}
        queue = deque([1])
        while queue:
            for w,_ in model.neighbors[queue.popleft()]:
                if w not in visited:
                    visited.add(w)
                    queue.append(w)
        assert len(visited)==3*n
        for row in rows:
            for x,y in combinations(row,2):
                a,b = model.coefficients(abs(x)),model.coefficients(abs(y))
                dot = inner(a,b) * (1 if (x>0)==(y>0) else -1)
                assert dot*(64+2*d) == -15*inner(a,a)
                pairs += 1
        raw = model.passing(rng,64)
        assert raw is not None and 32*literal_score(rows,raw)<3*len(rows)
        stats.append((len(rows),literal_score(rows,raw)))
        if n in (67,521):
            for decorated in (False,True):
                printed = tuple(row for block in print_native(rows,decorated)[2] for row in block)
                full = lift_named_word(rows,raw,decorated)
                assert literal_score(printed,full)==literal_score(rows,raw)
                shuffled,_ = transformed(printed,rng)
                output = passing_printed_word(shuffled,rng,64)
                assert output is not None and 32*literal_score(shuffled,output)<3*len(rows)
                printed_checks += 2*len(printed)
    # A real 108-fold hub on an irregular incidence tree. All missing regular branches
    # interact through shared coordinates, even for different nonadjacent old sites.
    rows = tuple((rng.choice((-1,1)),2*i+2,-(2*i+3)) for i in range(108))
    model = SignedShellFilter(rows)
    assert model.radius==64 and model.seed_count == 217+216*64
    lo,hi = sqrt_bounds(214)
    ideal = (1-(lo+hi)*shell_ratio(64))/216
    chosen = rows[17]
    cols = {abs(v): model.coefficients(abs(v)) for v in chosen}
    for dot,norm2 in correlations([chosen],cols):
        assert dot<0 and (ideal+F(1,10**10))**2*norm2 < dot*dot < (ideal-F(1,10**10))**2*norm2
        pairs += 1
    raw = model.passing(rng,64)
    assert raw is not None and 32*literal_score(rows,raw)<3*len(rows)
    stats.append((len(rows),literal_score(rows,raw)))
    for dec in (False,True):
        printed = [r for b in print_native(rows,dec)[2] for r in b]
        shuffled,_ = transformed(printed,rng)
        result = passing_printed_word(shuffled,rng,64)
        assert result is not None and 32*literal_score(shuffled,result)<3*len(rows)
        printed_checks += len(printed)
    corners = tuple(tuple(sign*(j+1) for j,sign in enumerate(signs)) for signs in product((-1,1),repeat=3))
    assert all(loss(corners,dict(zip((1,2,3),w)))==1 for w in product((0,1),repeat=3))
    for dec in (False,True):
        printed = [r for b in print_native(corners,dec)[2] for r in b]
        shuffled,_ = transformed(printed,rng)
        assert passing_printed_word(shuffled,rng,8) is None
        printed_checks += len(printed)
    return stats,pairs,printed_checks


if __name__ == '__main__':
    rng=Random(108109)
    print('Certified loss billionths and independent edge recurrences',endpoint_checks(),flush=True)
    print('Integer normal thresholds and draws',integer_normal_checks(rng),flush=True)
    print('Padded Gram entries and signed transports',compression_controls(rng),flush=True)
    print('Original clause/loss pairs, pair correlations and printed rows',passing_controls(rng),flush=True)
    print('Connected mixed input with cyclic balls, clauses and actual loss',mixed_short_cycles(rng),flush=True)
