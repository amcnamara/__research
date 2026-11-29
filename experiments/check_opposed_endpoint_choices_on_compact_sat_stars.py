"""Compare reversal orbits, affine price bounds and complete original-layout words."""

from collections import Counter
from fractions import Fraction as F
from itertools import permutations, product
from math import comb
from random import Random

from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import literal_score, transformed
from check_unequal_pivot_stars_from_folded_queries import flip_masks, fold
from high_girth_tables_for_balanced_pivot_sources import lift_table, smooth_sections
from interpolating_opposite_row_differences_on_the_near_odd_source import passing_printed
from opposed_endpoint_choices_on_compact_sat_stars import (
    complete_printed_exterior, price_exterior, reversal_nae_cost, reversal_or_cost,
)
from scoring_pivot_words_from_comparison_histograms import comparison_count


def direct_orbits():
    evaluations = 0
    for half in range(1, 5):
        width = 2 * half
        for pattern in range(1 << width):
            equal = [(pattern >> i) & 1 for i in range(width)]
            a, b = sum(equal[:half]), sum(equal[half:])
            observations = Counter()
            ordinary = nae = 0
            for signs in product(range(2), repeat=width):
                pairs = [(s, s ^ (1 - e)) for s, e in zip(signs, equal)]
                false = [int(x == y == 0) for x, y in pairs]
                observations[sum(false[:half]), sum(false[half:])] += 1
                costs, misses = [], []
                for h in range(2):
                    truths = [(h ^ (i >= half), x, y) for i, (x, y) in enumerate(pairs)]
                    bad = sum(not any(row) for row in truths)
                    inverse = sum(all(row) for row in truths)
                    costs.append(bad)
                    misses.append(sum(all(p == u for u in (x, y)) for p, x, y in truths))
                    assert misses[-1] == bad + inverse
                    spins = [tuple(2*v-1 for v in row) for row in truths]
                    assert 4*(inverse-bad) == sum(p+x+y+p*x*y for p, x, y in spins)
                ordinary += min(costs)
                nae += min(misses)
                evaluations += 2
            assert all(observations[i, j] == comb(a, i)*comb(b, j)*2**(width-a-b)
                       for i in range(a+1) for j in range(b+1))
            assert F(ordinary, 2**width) == reversal_or_cost(a, b)
            assert F(nae, 2**width) == reversal_nae_cost(a+b)
    return evaluations


def finite_planes():
    ae = F(16333, 163840)
    upper_slope = F(3231615, 16777216)
    cross_slope = F(5464125, 917504)
    reference = F(45, 16)
    low, high, cross = F(973, 16333), F(144340, 646323), F(57344, 121425)
    touched = [set() for _ in range(3)]
    for k in range(31):
        rad = k - 2*reversal_nae_cost(k)
        assert rad <= F(6435, 2048) + (k-15)*F(6435, 65536)
    for a, b in product(range(16), repeat=2):
        k, j = a+b, abs(a-b)
        u = F(comparison_count(a, b), 225)
        price = reversal_or_cost(a, b)
        lower = 30*ae*(1-F(j, 15)) + F(3667, 16384)*(k-15)
        upper = (F(966857, 4194304)*k - upper_slope*j)
        pair_upper = reference + F(3667, 16384)*(k-15) + cross_slope*(u-cross)
        assert lower <= price <= upper and price <= pair_upper
        for contacts, plane in zip(touched, (lower, upper, pair_upper)):
            if plane == price:
                contacts.add(tuple(sorted((a,b))))
        alternate = sum(comb(k, i)*abs(2*i-k+a-b) for i in range(k+1))
        assert price == (k-F(alternate,2**k))/4
    assert touched == [{(7,7),(8,8),(0,15)}, {(0,0),(9,15),(10,15)}, {(7,8),(0,15)}]
    mixtures = [
        {(7,7):(1-low)/2, (8,8):(1-low)/2, (0,15):low},
        {(0,0):F(501983,1292646), (10,15):F(68963,215441), (9,15):F(376885,1292646)},
        {(7,8):F(1536,1619), (0,15):F(83,1619)},
    ]
    for weights, wanted, is_cross in zip(mixtures, (low, high, cross), (False,False,True)):
        assert sum(weights.values()) == 1
        assert sum(w*(a+b) for (a,b),w in weights.items()) == 15
        assert sum(w*reversal_or_cost(a,b) for (a,b),w in weights.items()) == reference
        measured = sum(w*(F(comparison_count(a,b),225) if is_cross else F(abs(a-b),15))
                       for (a,b),w in weights.items())
        assert measured == wanted
    eta = F(1, 2**25)
    assert F(1619,8192)-31*eta > F(19763,100000)
    assert low-27*eta/ae > F(5956,100000)
    assert high+54*eta/upper_slope < F(22334,100000)
    assert cross-810*eta/cross_slope > F(47225,100000)
    assert 2*((1-F(59,125))/(1-F(1,4)))**2 == F(15488,15625) < 1
    return float(low), float(high), float(cross)


def folded_orientations(rng):
    """Actual one-coordinate reweighted row tokens, proper pairs and distinct scopes/indices."""
    kernels = {}
    for scope, bank in product(range(3), range(2)):
        projection = [(label >> scope) & 1 for label in range(1, 8)]
        tokens = Counter()
        for mask, weight in flip_masks(1 << bank, projection, 1, 4):
            for g in range(128):
                u, s = fold(g, 127)
                v, t = fold(g ^ mask, 127)
                if u != v:
                    tokens[u,s,v,t] += weight
        assert all(tokens[u,1-s,v,1-t] == w for (u,s,v,t),w in tokens.items())
        kernels[scope, bank] = tokens
    checked = 0
    for _ in range(12):
        bits = [[[rng.randrange(2) for _ in range(4)] for _ in range(64)] for _ in range(3)]
        marginals = {}
        for (scope, bank), tokens in kernels.items():
            for i,j in permutations(range(4), 2):
                table = Counter()
                for (u,s,v,t), weight in tokens.items():
                    table[bits[scope][u][i]^s, bits[scope][v][j]^t] += weight
                marginals[scope,bank,i,j] = table
        measured = Counter()
        for s,t in permutations(range(3),2):
            for i,j,k,l in permutations(range(4)):
                for (x,y), wx in marginals[s,0,i,j].items():
                    for (u,v), wu in marginals[t,1,k,l].items():
                        measured[x==y,u==v,x==y==0,u==v==0] += wx*wu
                        checked += 1
        for a,b in product(range(2),repeat=2):
            total = sum(w for (c,d,_,_),w in measured.items() if (a,b)==(c,d))
            for i,j in product(range(a+1), range(b+1)):
                assert measured[a,b,i,j]*2**(a+b) == total
    return checked


def orbit_tv(stars, word):
    """Total variation on unordered pairs of (equal rows, doubly false rows) by bank."""
    records, ideal = Counter(), Counter()
    for signed, weight in stars:
        pairs = [(word[abs(a)]^(a<0), word[abs(b)]^(b<0))
                 for a,b in zip(signed[::2],signed[1::2])]
        a,b = (int(x==y) for x,y in pairs)
        i,j = (int(x==y==0) for x,y in pairs)
        records[tuple(sorted(((a,i),(b,j))))] += weight
        for u,v in product(range(a+1),range(b+1)):
            ideal[tuple(sorted(((a,u),(b,v))))] += F(weight,2**(a+b))
    return sum(abs(ideal[key]-records[key]) for key in ideal.keys()|records.keys())/(2*records.total())


def lifted_histograms():
    parents = [(s,2*s,3*t,4*t) for s,t in product((1,-1),repeat=2)]
    # Each occurrence has its own start. At time zero all four rows look doubly false.
    word = {1+4*v+i: int(parents[i][v]<0) for v,i in product(range(4),repeat=2)}
    walk_errors = []
    for ell in (0,1,2,4,6,8):
        stars = [(star,w) for _,star,w in smooth_sections(parents,ell)]
        walk_errors.append(orbit_tv(stars,word))
    assert walk_errors[0]==F(3,4) and 0<walk_errors[-1]<F(2,25)
    assert all(x>y for x,y in zip(walk_errors,walk_errors[1:]))
    tuples = list(product(range(2),repeat=4))
    subsets = [tuples[:i]+tuples[i+1:] for i in range(4)]
    lifted = [(star,1) for _,star in lift_table(parents,subsets,2)]
    errors = [orbit_tv(lifted,dict(enumerate(bits,1))) for bits in product(range(2),repeat=8)]
    assert 0<max(errors)<=F(2,16)
    return list(map(float,walk_errors)), max(errors)


def joined_comparison(adverse):
    """Identical full row parities. The distorted signing keeps all pair counts of the guide."""
    size = 128
    regular = size*15//16
    representatives = []
    for z in range(1<<14):
        i, j = (z&255).bit_count(), (z>>8).bit_count()
        paired_score = min(i,j)+min(8-i,7-j)
        representatives.append((paired_score,z))
    representatives.sort()
    rows, guide, perfect = [], {}, {}
    for index in range(size):
        neutral = index>=regular
        a,b = (15,0) if neutral else (8,7)
        if neutral:
            orientations = (1<<15)-1 if index%2 else 0
        elif adverse:
            orientations = 15+(7<<8)
        else:
            pos = ((2*(index//2)+1)*len(representatives))//regular
            orientations = representatives[pos][1]
        if index%2 and not neutral:
            orientations ^= (1<<15)-1
        equal_index = 0
        for slot in range(30):
            left = size+1 if slot==0 else size+1+60*neutral+2*slot
            right = size+2+60*neutral+2*slot
            is_equal = slot<a or 15<=slot<15+b
            first = (orientations>>equal_index)&1 if is_equal else index%2
            equal_index += is_equal
            second = first^int(not is_equal)
            pivot = (index+1) if slot<15 else -(index+1)
            rows.append((pivot, (-1)**first*left, (-1)**second*right))
            guide[left] = guide[right] = perfect[left] = 0
            perfect[right] = int(is_equal)
    return rows, guide, perfect


def complete_words(rng):
    signatures = []
    native = []
    for adverse in (False,True):
        rows, guide, perfect = joined_comparison(adverse)
        signatures.append([(tuple(map(abs,row)),sum(v<0 for v in row)%2) for row in rows])
        price = price_exterior(rows,guide)
        assert price.comparison_error == F(7,15)
        assert price.equal_counts=={(8,7):120,(15,0):8}
        assert (32*price.failed_rows>=3*len(rows))==adverse
        assert literal_score(rows,price.word)==price.failed_rows
        missed_odd = sum(sum(price.odd_word[abs(v)]^(v<0) for v in row)%2==0 for row in rows)
        assert price.parity_bias==1-F(2*missed_odd,len(rows))
        assert price_exterior(rows,perfect).failed_rows==0
        for decorated in (False,True):
            _,_,blocks = print_native(rows,decorated)
            received, naming = transformed([row for block in blocks for row in block],rng)
            boundary = {abs(naming[v]): bit^(naming[v]<0) for v,bit in guide.items()}
            word, measured = complete_printed_exterior(received,boundary)
            assert literal_score(received,word)==price.failed_rows==measured.failed_rows
            assert all(word[v]==value for v,value in boundary.items())
            assert measured.comparison_error==price.comparison_error
            assert measured.orbit_losses==price.orbit_losses
            native.append((len(received),price.failed_rows))
        if not adverse:
            # Select the planted record on a rank-small, signed subfamily from its print alone.
            simple = [(p,abs(a),abs(b) if p>0 else -abs(b)) for p,a,b in rows]
            _,_,blocks = print_native(simple,False)
            printed,_ = transformed([row for block in blocks for row in block],rng)
            answer = passing_printed(printed,2,rng,samples_per_rank=2)
            assert answer is not None and literal_score(printed,answer[0])==answer[1].errors
            assert 32*answer[1].errors < 3*len(simple)
    assert signatures[0]==signatures[1]
    return native


if __name__=="__main__":
    print(f"{direct_orbits():,} literal pivot choices and all signed reversal histograms")
    print("256 exact OR prices, three sharp planes, 31 NAE rows; cutoff biases:",finite_planes())
    print(f"{folded_orientations(Random(28751)):,} weighted proper folded orientation cells")
    print("Full histogram discrepancies on square and numeric clones:",lifted_histograms())
    print("Original physical row counts and fixed-exterior scores:",complete_words(Random(33418)))
