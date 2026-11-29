"""Certificate for endpoint votes, distinct indices, and the actual two bounded-degree lifts."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import permutations, product
from math import comb, isqrt, sqrt
from random import Random

from balanced_pivot_degree_reduction import common_price, compiled_sections, section_layout
from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import literal_score, transformed
from check_unequal_pivot_stars_from_folded_queries import flip_masks, fold
from degree_mass_of_a_paired_exterior import common_scope_budget, neighbor_bias_center, shifted_absolute_mean
from high_girth_tables_for_balanced_pivot_sources import lift_table, optimal_word, ordinary_rows, smooth_sections
from recovering_signed_five_row_paths import recover_printed_junctions
from repairing_exterior_cuts_by_literal_votes import literal_vote_word
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word


def laws(edges, word):
    cells = defaultdict(lambda:[0]*4)
    for (a,b),weight in edges.items():
        x,y = word[abs(a)]^(a<0),word[abs(b)]^(b<0)
        cells[abs(a)][2*x+y] += weight
        cells[abs(b)][2*y+x] += weight
    return cells


def prices(cells):
    counts = [0]*5
    total = sum(sum(values) for values in cells.values())
    for c in cells.values():
        degree = sum(c)
        own = -c[0]-c[1]+c[2]+c[3]
        neighbor = -c[0]+c[1]-c[2]+c[3]
        pair = c[0]-c[1]-c[2]+c[3]
        mixed = c[1]+c[2]
        assert 4*c[2]-2*mixed == own-neighbor and 2*mixed == degree-pair
        counts[0] += abs(own)
        counts[1] += abs(neighbor)
        counts[2] += abs(pair)
        counts[3] += sum(abs(4*u-degree) for u in c)
        counts[4] += degree*int(100*c[2]<=degree)
    a,b,p,tv,low = (F(x,total) for x in counts)
    assert tv/8 <= (a+b+p)/2
    assert low <= (a+b+p)/(4*(F(1,4)-F(1,100)))
    return a,b,p,tv/8,low


def budgets():
    eta = F(1,2**25)
    tau,walk = eta/2**62,eta/60
    base = 5*eta/(1-eta)+2*eta
    own = 2*walk+6*tau+eta
    other = 4*walk+12*tau+eta
    shared = F(61,59)*base+4*walk+12*tau+eta
    tv = (own+other+2*shared)/2
    vote = tv/(F(1,4)-F(1,100))
    assert shared<9*eta and max(own,other)<F(11,10)*eta and tv<11*eta and vote<43*eta
    gap = common_price(15,F(1,4))-F(3,32)-43*eta
    edit = (F(1,960)-shared)/(2*(1+F(90,30_720_000-30)))
    assert gap>F(152,10**6) and edit>F(1,2000)
    degree_floor = 1 / (2 * other**2)
    scope_fraction = sqrt(2 * 30_720_000) * float(other)
    assert degree_floor > 494_000_000_000_000
    assert 2 * 30_720_000 * other**2 < F(1,4000)**2
    return tuple(float(x) for x in (own,other,shared,tv,vote,gap,edit,degree_floor,scope_fraction))


def genuine_right_rows():
    # All tables on the seven satisfying assignments of one ordinary OR. The small
    # exact experiment tests the sign identity, without imposing the asymptotic noise budget.
    satisfying = tuple(range(1,8))
    dom = (1<<7)-1
    kernels = []
    for coordinate in range(3):
        projection = tuple((y>>coordinate)&1 for y in satisfying)
        for f in range(4):
            kernels.append((coordinate,f,tuple(flip_masks(f,projection,1,4))))
    folded = Counter()
    honest = literal = 0
    for coordinate,f,masks in kernels:
        pivot = ((f>>((7>>coordinate)&1))&1)
        for mask,weight in masks:
            for g in range(128):
                h = g^mask
                a,sa = fold(g,dom)
                b,sb = fold(h,dom)
                folded[a,sa,b,sb] += weight
                ta,tb = (g>>6)&1,(h>>6)&1
                assert pivot or (ta^tb)
                honest += int(not pivot)
                literal += 1
    assert all(folded[a,1-sa,b,1-sb]==w for (a,sa,b,sb),w in folded.items())
    # Diagonal odd Fourier modes from literal query pairs and the independent fiber formula.
    mass = folded.total()
    multipliers = {}
    for beta in range(1,128):
        if beta.bit_count()%2==0:
            continue
        score = sum(w*(-1)**(((a&beta).bit_count()+sa+(b&beta).bit_count()+sb)%2)
                    for (a,sa,b,sb),w in folded.items())
        fiber_score = 0
        for coordinate in range(3):
            sizes = [sum((beta>>j)&1 for j,y in enumerate(satisfying) if (y>>coordinate)&1==x)
                     for x in (0,1)]
            price = 1
            for size in sizes:
                price *= ((-1)**size+F(1,2)**size)/2
            fiber_score += price/3
        assert F(score,mass)==fiber_score<=0
        multipliers[beta] = fiber_score
    rng = Random(615)
    for _ in range(20):
        v = [rng.choice((-1,1)) for _ in range(64)]
        direct = sum(w*(-1)**(sa+sb)*v[a]*v[b] for (a,sa,b,sb),w in folded.items())
        full = v+[-z for z in reversed(v)]
        spectrum = {j:sum(z*(-1)**((j&i).bit_count()) for i,z in enumerate(full)) for j in multipliers}
        assert F(direct,mass)==sum(c*c*multipliers[j] for j,c in spectrum.items())/128**2 <= 0
    return literal,honest,len(folded),len(multipliers),20


def injection_controls():
    balanced = {20: ([(1,2),(-1,-2)],[(1,-2),(-1,2)]),
                21: ([(1,2),(-1,-2),(1,2),(-1,-2)],
                     [(1,2),(-1,-2),(1,-2),(-1,2)])}
    k,scale = 4,7
    starts = section_layout(balanced,k)
    lifted = Counter()
    for _,_,rows in compiled_sections(balanced,1,k,scale):
        lifted.update((a,b) for p,a,b in rows)
    # Integer stars per source pivot are size^2 * ceil(scale/size) before injections.
    edges = Counter()
    for pos,neg in balanced.values():
        size = len(pos)
        for e in pos+neg:
            edges[e] += size*((scale+size-1)//size)
    def signed_score(values):
        return sum(w*(1 if (a<0)==(b<0) else -1)*values[abs(a)]*values[abs(b)]
                   for (a,b),w in edges.items())/edges.total()
    checks = 0
    worst = F(0)
    for bits in product((0,1),repeat=8):
        word = {i+1:x for i,x in enumerate(bits)}
        cells = laws(lifted,word)
        assert prices(cells)[:2]==(0,0)
        directed = [sum(c[j] for c in cells.values()) for j in range(4)]
        actual = F(directed[0]-directed[1]-directed[2]+directed[3],sum(directed))
        columns = [{v:F(2*word[start+i]-1) for v,start in starts.items()} for i in range(k)]
        means = {v:sum(z[v] for z in columns)/k for v in starts}
        predicted = (k*signed_score(means)-sum(map(signed_score,columns))/k)/(k-1)
        assert actual==predicted
        worst = max(worst,abs(actual))
        checks += 1
    return lifted.total(),checks,float(worst)


def distinct_starts():
    stars = [(1,2,3,4),(-1,-2,-3,-4)]
    base = Counter((a,b) for row in stars for a,b in zip(row[::2],row[1::2]))
    assert prices(laws(base,{i:1 for i in range(1,5)}))[:2]==(0,0)
    evidence = []
    for ell in (0,1,2,4,8,12):
        edges = Counter()
        for _,star,weight in smooth_sections(stars,ell):
            for a,b in zip(star[::2],star[1::2]):
                edges[a,b] += weight
        ones = {abs(v):1 for pair in edges for v in pair}
        own,neighbor,*_ = prices(laws(edges,ones))
        assert own == neighbor == F(3,4)**ell
        evidence.append(own)
    assert evidence[0]==1 and 0<evidence[-1]<F(1,10)
    return [float(x) for x in evidence]


def marked_table():
    stars = [(1,2,3,4),(-1,-2,-3,-4)]
    uniform = list(permutations(range(4)))
    layers = [uniform[:-1],uniform[1:]]
    rows = ordinary_rows(lift_table(stars,layers,4))
    full = ordinary_rows(lift_table(stars,[uniform,uniform],4))
    def table_error(tuples, slots):
        worst = F(0)
        for a,b in product(range(16),repeat=2):
            seen = sum(((a>>t[slots[0]])&1)*((b>>t[slots[1]])&1) for t in tuples)
            worst = max(worst,abs(F(seen,len(tuples))-F(a.bit_count()*b.bit_count(),16)))
        return worst
    rect = max(table_error(t,slots) for t in layers for slots in ((0,1),(2,3)))
    edges = Counter((a,b) for p,a,b in rows)
    paired = Counter((a,b) for p,a,b in full)
    rng = Random(872)
    largest = F(0)
    for _ in range(512):
        x = {v:rng.randrange(2) for v in range(1,17)}
        assert prices(laws(paired,x))[:2]==(0,0)
        own,neighbor,*_ = prices(laws(edges,x))
        largest = max(largest,own,neighbor)
        assert max(own,neighbor)<=4*rect
    assert largest>0
    return len(rows),512,rect,largest


def unmarked_counterexample():
    selections = [((2*i+1,5),i) for i in range(2)]
    groups = []
    for off in (0,5):
        group = []
        for (a,b),sign in selections:
            for s in (-1,1):
                group.append((s*(off+a),(-1)**sign*(off+b)))
        groups.append(group)
    stars = list(product(*groups))
    edges = Counter(pair for star in stars for pair in star)
    names = sorted({abs(v) for pair in edges for v in pair})
    for bits in product((0,1),repeat=len(names)):
        word = dict(zip(names,bits))
        words = Counter(tuple(word[abs(v)]^(v<0) for pair in star for v in pair) for star in stars)
        assert len(words)==16 and set(words.values())=={1}
        assert prices(laws(edges,word))[3]==F(1,4)
    return 2**len(names),len(stars),F(1,4)


def degree_controls():
    for d in range(1, 513):
        closed = F(d * comb(d-1, (d-1)//2), 2**(d-1))
        assert closed == shifted_absolute_mean(0, d)
        assert 2 * closed**2 >= d
    rng = Random(814)
    centers = local_visits = 0
    for n in range(3, 10):
        for trial in range(6):
            pairs = [(a*rng.choice((-1, 1)), b*rng.choice((-1, 1)))
                     for a in range(1, n+1) for b in range(a+1, n+1)
                     if b == a+1 or rng.randrange(4) <= trial % 4]
            degrees = Counter(abs(v) for pair in pairs for v in pair)
            word, expected, attained = neighbor_bias_center(pairs)
            literal = Counter(pairs)
            observed = Counter()
            for bits in product((0, 1), repeat=n):
                cells = laws(literal, dict(enumerate(bits, 1)))
                for v, (ff, ft, tf, tt) in cells.items():
                    observed[v] += abs(ft+tt-ff-tf)
                if all(word[i] == 2*bits[i-1]-1 for i in word):
                    assert prices(cells)[1] * 2 * len(pairs) == attained
                local_visits += len(cells)
            assert attained >= expected == F(observed.total(), 2**n)
            assert all(F(observed[v], 2**n) == shifted_absolute_mean(0, d)
                       for v, d in degrees.items())
            centers += 1
    # Opposite parallel signs cancel every neighbor field on the same address.
    parallel = [(1, 2), (-1, -2)]
    for bits in product((0, 1), repeat=2):
        assert prices(laws(Counter(parallel), dict(enumerate(bits, 1))))[1] == 0
    try:
        neighbor_bias_center(parallel)
    except ValueError:
        pass
    else:
        raise AssertionError("parallel incidences must retain their shared random bit")
    return 512, centers, local_visits


def literal_lifts(rows, word, cost, rng):
    total = 0
    for mode in (False, True):
        printed = [row for block in print_native(rows, mode)[2] for row in block]
        received, rename = transformed(printed, rng)
        recovered, decorated, mapping = recover_printed_junctions(received)
        named = {abs(rename[v]): bit ^ (rename[v] < 0) for v, bit in word.items()}
        source_names = {abs(v) for row in recovered for v in row}
        transported = {v: named[abs(mapping[v])] ^ (mapping[v] < 0) for v in source_names}
        actual = _physical_word(received, recovered, decorated, mapping, transported, cost)
        assert literal_score(received, actual) == cost
        total += len(received)
    return total


def walsh_controls():
    rng = Random(502)
    gram_entries = scores = raw = native = 0
    for q in (4, 16, 64):
        bits = q.bit_length()-1
        def transform(x):
            value = 0
            for j in range(0, bits, 2):
                a, b = (x >> j) & 1, (x >> (j+1)) & 1
                value |= b << j
                value |= (a^b) << (j+1)
            return value

        def sign(a, b):
            return (-1)**((a & b).bit_count() % 2)

        def bent(a):
            return (-1)**(sum((a >> j) & (a >> (j+1)) & 1 for j in range(0, bits, 2)) % 2)

        columns = list(map(transform, range(q)))
        for permutation in (range(q), columns, [a ^ b for a, b in enumerate(columns)]):
            assert set(permutation) == set(range(q))
            for u, v in product(range(q), repeat=2):
                assert sum(sign(u ^ v, w) for w in permutation) == q * (u == v)
                gram_entries += 1
        block = Counter({(sign(u, w)*(1+u), sign(u, columns[w])*(q+w+1)): 1
                         for u, w in product(range(q), repeat=2)})
        candidates = [tuple(int(bent(v) > 0) for v in range(q))*2]
        if q == 4:
            candidates.extend(product((0, 1), repeat=2*q))
        else:
            candidates.extend(tuple(rng.randrange(2) for _ in range(2*q)) for _ in range(12))
        for i, word in enumerate(candidates):
            a, b, c, *_ = prices(laws(block, dict(enumerate(word, 1))))
            assert a == F(1, q) and max(b, c) <= F(1, isqrt(q))
            if i == 0:
                assert b == F(1, isqrt(q))
            scores += 1

        rows = []
        plant = {}
        balance = Counter()
        names_at_pivot = defaultdict(set)
        for copy in range(30):
            offset = 2*q*copy
            for u, w in product(range(q), repeat=2):
                left, right = offset+1+u, offset+q+1+w
                p = 60*q+u*q+w+1
                plant[left], plant[right], plant[p] = 1-(copy%2), 1, 0
                a, b = sign(u, w)*left, sign(u, columns[w])*right
                mixed = (plant[left] ^ (a < 0)) != (plant[right] ^ (b < 0))
                rows.append((p if mixed else -p, a, b))
                balance[p] += int(mixed)
                names_at_pivot[p].update((left, right))
        assert set(balance.values()) == {15} and all(len(s) == 60 for s in names_at_pivot.values())
        assert literal_score(rows, plant) == 0
        assert all(sum(plant[abs(v)] ^ (v < 0) for v in row) % 2 for row in rows)
        for cap in (1, 3, 30, 60, q):
            expected = 30*q*min(cap, q)
            assert common_scope_budget(rows, cap) == expected
            # A literal subset of the target with that cap on all its names.
            subset = [row for row in rows if
                      (abs(row[2])-abs(row[1])-q) % q < min(cap, q)
                      and (abs(row[1])-1)//(2*q) < cap]
            actual_degrees = Counter(abs(v) for row in subset for v in row)
            assert max(actual_degrees.values()) <= cap
            assert len(subset) == min(cap, 30)*q*min(cap, q) <= expected
        if q == 4:
            native += literal_lifts(rows, plant, 0, rng)
        raw += len(rows)
    return gram_entries, scores, raw, native


def actual_star_readouts():
    # A strength-two sign array on the same sixty addresses realizes the endpoint
    # identity on a compact 15+15 bank with short incidence cycles.
    rows = []
    for pivot in range(64):
        for i in range(30):
            a,b = 65+2*i,66+2*i
            a_sign = (pivot & (2*i+1)).bit_count()%2
            b_sign = (pivot & (2*i+2)).bit_count()%2
            rows.append((pivot+1 if i<15 else -pivot-1,-a if a_sign else a,-b if b_sign else b))
    rng = Random(937)
    full_count = raw_count = 0
    edges = Counter((a,b) for p,a,b in rows)
    for step in range(128):
        x = {i:rng.randrange(2) for i in range(65,125)}
        cells = laws(edges,x)
        assert prices(cells)==(0,0,0,0,0)
        orig = literal_score(rows,optimal_word(rows,x))
        price,word = literal_vote_word(rows,x)
        assert price==orig
        raw_count += len(rows)
        if step==0:
            full_count += literal_lifts(rows, word, price, rng)
    return raw_count,full_count


def main():
    print("Marked biases, TV, voted fraction, fair gap, signed edit floor, degree floor and scope overlap",budgets(),flush=True)
    print("Genuine right-query tokens, active truths, folded atoms, characters, other proofs",genuine_right_rows(),flush=True)
    print("Enumerated injected rows, banks and maximum pair bias",injection_controls(),flush=True)
    print("Distinct-start own and neighbor bias at lengths 0,1,2,4,8,12",distinct_starts(),flush=True)
    print("Trimmed rows, center words, pair rectangles and surviving local bias",marked_table(),flush=True)
    print("All-word unmarked uniformity and its named-site counterexample",unmarked_counterexample(),flush=True)
    print("Binomial degrees, derived centers and literal named-site visits", degree_controls(), flush=True)
    print("Walsh Gram entries, signed words, balanced planted rows and shuffled native rows", walsh_controls(), flush=True)
    print("15+15 ordinary comparisons and completely shuffled microscopic rows",actual_star_readouts(),flush=True)


if __name__=="__main__":
    main()
