"""Honest noise, exact cross-row pricing, raw and microscopic interpolation controls."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
from random import Random

from balanced_pivot_degree_reduction import section_rows
from check_choosing_pivot_polarities_before_exterior_pairs import cyclic_sources, odd_plant
from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import literal_score, transformed
from choosing_pivot_polarities_before_exterior_pairs import odd_literal_word
from conditional_implication_moments import solve_gf2
from equality_sign_queries import rank
from interpolating_opposite_row_differences_on_the_near_odd_source import (
    CrossRowSampler, integer_weights, passing_printed,
)


def folded(name,mask):
    rep = min(name,mask^name)
    return rep,int(name!=rep)


def honest_test(projection,noise):
    """Run all long-code functions and noise masks on a small satisfying table."""
    k = max(projection)+1
    width = len(projection)
    full_u,full_w = (1<<k)-1,(1<<width)-1
    atoms = Counter()
    collision = Counter()
    exponent = 0
    for f,g,mask in product(range(1<<k),range(1<<width),range(1<<width)):
        count = mask.bit_count()
        prob = noise**count*(1-noise)**(width-count) / (1<<(k+width))
        h = 0
        for index,u in enumerate(projection):
            first = f>>u&1
            left = g>>index&1
            right = left ^ 1 ^ first ^ (first*(mask>>index&1))
            h |= right<<index
            assert first or left or right
            assert ((first+left+right)%2==0) == bool(first*(mask>>index&1))
            exponent += 1
        p,np = folded(f,full_u)
        a,na = folded(g,full_w)
        b,nb = folded(h,full_w)
        if a==b:
            collision[na^nb] += prob
        else:
            labels = (p+1,(1<<k)+a+1,(1<<k)+b+1)
            row = tuple(-v if sign else v for v,sign in zip(labels,(np,na,nb)))
            atoms[row] += prob
    eq = ((1-noise)/2)**k
    opposite = ((1+noise)/2)**k
    assert collision[0]<=eq and collision[1]<=opposite
    assert sum(atoms.values())+sum(collision.values())==1
    # All masks share the all-zero bit at position zero as a possible honest old coordinate.
    return atoms,collision,exponent


def honest_controls():
    evaluations = retained = lifts = 0
    for projection in ((0,1),(0,0,1),(0,1,2,3)):
        k = max(projection)+1
        mixture = Counter()
        collisions = 0
        for noise in (F(1,8),F(1,128)):
            atoms,dropped,total = honest_test(projection,noise)
            for row,w in atoms.items():
                mixture[row] += w/2
            collisions += sum(dropped.values())/2
            evaluations += total
        rows = sorted(mixture)
        probabilities = [mixture[row]/(1-collisions) for row in rows]
        rho = F(1,32)
        multiplicities = integer_weights(probabilities,rho)
        total = sum(multiplicities)
        assert all(p/(1+rho)<=F(n,total)<=(1+rho)*p
                   for p,n in zip(probabilities,multiplicities))
        for ref,coord in enumerate(projection):
            word = {}
            for row in rows:
                p,a,b = map(abs,row)
                word[p] = ((p-1)>>coord)&1
                for x in (a,b):
                    word[x] = ((x-1-(1<<k))>>ref)&1
            assert not literal_score(rows,word)
            even = [sum(word[abs(v)]^(v<0) for v in row)%2==0 for row in rows]
            assert all(not bad or (word[abs(row[0])]^(row[0]<0)) for row,bad in zip(rows,even))
            # Numerator before trimming is at most the unconditioned honest error.
            mean_noise = F(17,256)
            assert sum(mixture[row] for row,bad in zip(rows,even) if bad)<=mean_noise/2
            by_pivot = defaultdict(lambda:([],[]))
            for row,n,bad in zip(rows,multiplicities,even):
                by_pivot[abs(row[0])][row[0]<0].append([row,n,bad])
            kept = 0
            kept_errors = 0
            for pivot,sides in by_pivot.items():
                weights = [sum(n for _,n,_ in side) for side in sides]
                target = min(weights)
                for side in sides:
                    left = target
                    for row,n,bad in side:
                        used = min(n,left)
                        left -= used
                        kept += used
                        kept_errors += used*bad
                    assert not left
            imbalance = 1-F(kept,total)
            assert imbalance <= collisions/(1-collisions)+rho
            if kept:
                bound = (1+rho)*(mean_noise/2)/((1-collisions)*(1-imbalance))
                assert F(kept_errors,kept)<=bound
            retained += len(rows)
            # An injected exterior clone may come from the same original several times.
            pivot,sides = next((p,side) for p,side in by_pivot.items() if all(side))
            chosen = [sides[0][j%len(sides[0])][0][1:] for j in range(15)]
            chosen += [sides[1][j%len(sides[1])][0][1:] for j in range(15)]
            originals = sorted({abs(v) for pair in chosen for v in pair})
            starts = {v:1+60*j for j,v in enumerate(originals)}
            fresh = 60*len(originals)+1
            output = section_rows(chosen,range(60),starts,fresh)
            clone_word = {starts[v]+i:word[v] for v in originals for i in range(60)}
            clone_word[fresh] = word[pivot]
            assert literal_score(output,clone_word)==0
            for j,(row,edge) in enumerate(zip(output,chosen)):
                old = (pivot if j<15 else -pivot,*edge)
                assert [word[abs(v)]^(v<0) for v in old] == [clone_word[abs(v)]^(v<0) for v in row]
                lifts += 1
    eta = F(1,2**25)
    assert 2*F(3,4)**64<eta
    error_bound = (1+eta)**2*eta**2/(2*(1-3*eta)*(1-eta))
    assert F(1,2)*eta**2 < error_bound < eta**2
    return evaluations,retained,lifts


def sharp_price():
    ratios = []
    for i,j in product(range(16),repeat=2):
        q = F(i*j+(15-i)*(15-j),225)
        if q:
            ratios.append((F(min(i,j),15)/q,i,j))
        else:
            assert not min(i,j)
    assert max(ratios)==(F(165,137),11,11)
    assert 2*F(303,385)**3<1
    # Mix zero-cost stars with equally split 11/11 stars to meet the strict boundary exactly.
    rows = []
    fresh = 178
    for p in range(1,177):
        for side in (0,1):
            equal = 11 if p<=90 else 15*side
            false = 5+(p%2) if p<=90 else 0
            for j in range(15):
                u = 1 if (side,j)==(0,0) else fresh
                v = fresh+1
                fresh += 2
                aa = int(false<=j<equal)
                bb = int(j>=false)
                rows.append((p+1 if not side else -(p+1),-u if aa else u,-v if bb else v))
    model = CrossRowSampler(rows,set(range(2,178)))
    scored = model.score(0)
    assert scored.pair_error==F(137,440) and scored.errors==495
    assert 32*scored.errors==3*len(rows) and literal_score(rows,scored.word)==495
    return len(ratios),len(rows),scored.errors


def noisy_square():
    raw,_,pivots = cyclic_sources()
    rows,plant = odd_plant(raw,pivots,Random(1))
    index = next(i for i,(p,_,_) in enumerate(rows) if (p<0)!=plant[abs(p)])
    p,a,b = rows[index]
    rows[index] = p,a,-b
    assert odd_literal_word(rows) is None and not literal_score(rows,plant)
    return rows,pivots,plant


def trial_controls(rng):
    rows,pivots,plant = noisy_square()
    model = CrossRowSampler(rows,pivots)
    assert model.rank == rank(model.equation(i)[0] for i in range(model.pair_count)) == 118
    bits = sum(plant[v]<<i for i,v in enumerate(model.names))
    mismatches = 0
    for index in range(model.pair_count):
        h,b = model.equation(index)
        mismatches += ((h&bits).bit_count()%2)!=b
    assert mismatches==15 and model.score(bits).pair_error==F(1,930)
    assert model.score(0).errors==176
    good = outputs = 0
    for _ in range(40):
        returned = model.trial(rng)
        if returned is not None:
            assert returned.errors==literal_score(rows,returned.word)
            assert 32*returned.errors<3*len(rows) or returned.pair_error>=F(137,440)
            outputs += 1
            good += 32*returned.errors<3*len(rows)
    assert good and good<=outputs
    class Reject:
        def getrandbits(self,width):
            return (1<<width)-1
    assert model.trial(Reject()) is None
    actual = []
    printed_count = 0
    for decorated in (False,True):
        _,_,blocks = print_native(rows,decorated)
        printed,names = transformed([r for block in blocks for r in block],rng)
        word,result = passing_printed(printed,64,rng,{abs(names[p]) for p in pivots})
        assert set(word)=={abs(v) for row in printed for v in row}
        assert result.errors==literal_score(printed,word) and 32*result.errors<3*len(rows)
        actual.append(result.errors)
        printed_count += len(printed)
    return model.pair_count,model.rank,outputs,good,actual,printed_count


def bias_and_occupancy_controls():
    tests = collisions = 0
    for n in range(1,7):
        biases = (F(1,8),F(1,3),F(1,2))
        for generators in ((0,),tuple(1<<i for i in range(0,n,2)),((1<<n)-1,)):
            image = {0}
            for g in generators:
                image |= {x^g for x in image}
            dimension = len(image).bit_length()-1
            for coset,beta in product(range(1<<n),biases):
                prob = sum(beta**((x^coset).bit_count())*(1-beta)**(n-(x^coset).bit_count()) for x in image)
                assert prob <= (1-beta)**(n-dimension)
                tests += 1
    for n,m in product(range(2,7),range(2,7)):
        states = {0:1}
        for _ in range(m):
            nxt = Counter()
            for k,ways in states.items():
                nxt[k] += ways*k
                nxt[k+1] += ways*(n-k)
            states = nxt
        enum = Counter(len(set(word)) for word in product(range(n),repeat=m))
        assert {k:v for k,v in states.items() if v}==enum
        collisions += n**m
    return tests,collisions


def regular_interpolation(rng):
    width,degree = 540,512
    rows = []
    corruption = 0
    first_pivot = 2*width+1
    for shift in range(degree):
        for group in range(width//30):
            p = first_pivot+(width//30)*shift+group
            for j in range(30):
                i = 30*group+j
                u,v = i+1,width+1+(i+shift)%width
                sign = int(j>=15)
                first = rng.randrange(2)
                # All planted bits are zero. Only a truly inactive row can flip parity.
                bad = sign and rng.randrange(16)==0
                corruption += bad
                second = first ^ 1 ^ sign ^ bad
                rows.append((-p if sign else p,-u if first else u,-v if second else v))
    model = CrossRowSampler(rows)
    assert len(model.names)==1080 and len(model.stars)==9216 and len(rows)==276480
    assert len(model.names)<=4*model.rank<=4*len(model.names)
    assert 15*len(model.stars)>=128*model.rank
    assert not literal_score(rows,dict.fromkeys({abs(v) for row in rows for v in row},0))
    # Test inconsistency directly before any returned word can be scored.
    inconsistent = 0
    distinct = []
    for _ in range(16):
        addresses = [rng.randrange(model.pair_count) for _ in range(model.draws)]
        inactive_ids = {(i//225,i%15) for i in addresses}  # here the inactive side is negative
        distinct.append(len(inactive_ids))
        inconsistent += solve_gf2(model.equation(i) for i in addresses) is None
    assert inconsistent==16 and min(distinct)>=2*model.rank
    return len(rows),model.rank,corruption,inconsistent,min(distinct)


if __name__ == "__main__":
    print("Folded honest truth evaluations, retained sign words and lifted coherent rows",honest_controls(),flush=True)
    print("Nonzero price cells, strict boundary rows and exact fail count",sharp_price(),flush=True)
    print("Cross pairs, rank, consistent/passing trials, full scores and native rows",
          trial_controls(Random(5101457)),flush=True)
    print("Biased affine-coset and occupancy comparisons",bias_and_occupancy_controls(),flush=True)
    print("Degree-512 old rows, rank, honest exceptions, inconsistent trials and minimum distinct IDs",
          regular_interpolation(Random(51260)),flush=True)
