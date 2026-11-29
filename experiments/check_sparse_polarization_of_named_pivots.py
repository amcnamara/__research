"""Exact scalar support planes, signed graphic flats, replica bounds and literal readouts."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb
from random import Random

from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import literal_score, transformed
from critical_bias_of_independent_exterior_components import bank_cost, two_rate
from polarizing_a_subset_of_the_named_pivots import (
    MarkedPivots, disjoint_pivots, physical_marked_word, quarter_tails,
)
from small_components_of_the_balanced_exterior import ExteriorComponents


BASE = Q(1,4)
CUTOFF = Q(3,32)
H0 = two_rate(BASE, BASE)
MARK_FRACTION = 1-CUTOFF/H0


def exact_prices():
    n = 15
    counts = [(z,n-z-h,h) for z in range(n+1) for h in range(n-z+1)]
    corners = 0
    gaps = []
    for top in (2,4):
        banks = {k:quarter_tails((0,)*k[0]+(1,)*k[1]+(top,)*k[2]) for k in counts}
        smallest = None
        for left,right in product(counts, repeat=2):
            price = Q(sum(a*b for a,b in zip(banks[left],banks[right])),30*4**30)
            plane = H0*(1-Q(left[0]+right[0],n))
            tight = (left == right == (0,n,0) or (left[0] == n and right[0] == 0)
                     or (right[0] == n and left[0] == 0))
            assert price >= plane and (price == plane) == tight
            if price > plane:
                smallest = price-plane if smallest is None else min(smallest,price-plane)
            corners += 1
        gaps.append(smallest)
    rng = Random(35146)
    heterogeneous = 0
    for n in range(2,9):
        h = two_rate(BASE, BASE, n)
        for _ in range(30):
            rates = [Q(rng.randrange(19),18) for _ in range(2*n)]
            deficit = sum(max(0,BASE-q) for q in rates)/(2*n)
            assert bank_cost(tuple(rates[:n]), tuple(rates[n:]))/(2*n) >= h*(1-8*deficit)
            heterogeneous += 1
    assert H0 == Q(27065987806868645,288230376151711744)
    assert Q(1,630) < MARK_FRACTION < Q(2,630)
    return corners, heterogeneous, gaps, MARK_FRACTION


def triangle_restrictions():
    rng = Random(651146)
    checks = fits = leaks = full = 0
    for sample in range(16):
        rows = []
        for c in range(4):
            for p,(i,j) in enumerate(combinations(range(3),2),1):
                a,b = 4+3*c+i,4+3*c+j
                rows.append((p if c<2 else -p,
                             -a if sample and rng.randrange(2) else a,
                             -b if sample and rng.randrange(2) else b))
        model = ExteriorComponents(rows,2)
        for mask in range(8):
            marked = [p for p in range(1,4) if mask >> (p-1) & 1]
            consistent = False
            for values in product((0,1),repeat=len(marked)):
                orientation = dict(zip(marked,values))
                possible = True
                expected_leaks = 0
                for c,sites in model.sites.items():
                    cuts = []
                    for bits in product((0,1),repeat=3):
                        word = dict(zip(sites,bits))
                        parities = [(word[abs(a)] ^ word[abs(b)] ^ (a<0) ^ (b<0))
                                    for _,a,b in model.by_component[c]]
                        if all(p not in marked or parities[p-1] ^ orientation[p] ^ (c in (-10,-13)) == 1
                               for p in range(1,4)):
                            cuts.append(parities)
                    possible &= bool(cuts)
                    expected_leaks += sum(p not in marked and len({v[p-1] for v in cuts}) == 1
                                          for p in range(1,4))
                try:
                    law = MarkedPivots(model,marked,orientation)
                except ValueError:
                    assert not possible
                else:
                    assert possible and len(law.leaks) == expected_leaks
                    for i,(p,_,_) in enumerate(model.rows):
                        if abs(p) in marked:
                            assert law.quarters[i] == 2*int(orientation[abs(p)] != (p < 0))
                        else:
                            assert (law.quarters[i] != 1) == (i in law.leaks)
                    loss,word = law.word()
                    assert loss == literal_score(rows,word) <= law.mean
                    fits += 1
                    leaks += bool(law.leaks)
                    if sample == 0 and len(marked) <= 2:
                        roots = sorted(set(law.root.values()))
                        total = 0
                        for flips in product((0,1),repeat=len(roots)):
                            fixed = dict(zip(roots,flips))
                            exterior = {v:law.base[v]^fixed[r] for v,r in law.root.items()}
                            flags = Counter()
                            for p,a,b in model.rows:
                                flags[p] += int(exterior[abs(a)]==(a<0) and exterior[abs(b)]==(b<0))
                            total += sum(min(flags[p],flags[-p]) for p in model.pivots)
                            full += 1
                        assert Q(total,2**len(roots)) == law.mean
                consistent |= possible
                checks += 1
            try:
                MarkedPivots(model,marked)
            except ValueError:
                assert not consistent
            else:
                assert consistent
    return checks,fits,leaks,full


def replica_controls():
    eta = Q(1,2**25)
    tau = 18*eta
    checks = 0
    for u_error in (-2*tau,Q(0),2*tau):
        u = Q(1,2)+u_error
        for j in (Q(k,1024) for k in range(258)):
            if j > u/2:
                continue
            probabilities = (1-u+j,u-2*j,j)
            values = (0,-Q(1,3),Q(1,3))
            mean = sum(p*x for p,x in zip(probabilities,values))
            variance = sum(p*(x-mean)**2 for p,x in zip(probabilities,values))
            assert variance == Q(13,324)-(j-Q(1,9))**2+2*j*u_error/3-u_error**2/9
            assert variance <= Q(13,324)+3*tau and max(values)-mean <= Q(1,2)+tau
            checks += 1
    v, bound = Q(13,324)+3*tau,Q(1,2)+tau
    alpha = Q(29,500)
    assert Q(1,625)*alpha**2/(2*(v+bound*alpha/3))-2400*eta*Q(7,10) > Q(1,300000)
    assert (1-Q(1,500))*(Q(1,16)-tau*625/3)-Q(4,9)*Q(9,1000) > alpha
    # Every named two-word product, its exact second moment and exhaustive sample variance.
    rng = Random(22543)
    stars = [[(2*i+r,2*i+r+1,rng.randrange(2),rng.randrange(2)) for r in (0,2)]
             for i in range(4)]
    words = list(range(1<<9))
    flags = [[int(((w>>a)&1)==s and ((w>>b)&1)==t)
              for row in stars for a,b,s,t in row] for w in words]
    weights = [rng.randrange(1,6) for _ in words]
    mass = sum(weights)
    rates = [Q(sum(n*row[e] for n,row in zip(weights,flags)),mass) for e in range(8)]
    # Group identical full records for the exhaustive replica sum.
    collapsed = Counter()
    for f,w in zip(flags,weights):
        collapsed[tuple(f)] += w
    scores = [0]*8
    for a,x in collapsed.items():
        for b,y in collapsed.items():
            for e in range(8):
                scores[e] += x*y*(3*a[e]-1)*(3*b[e]-1)
    assert [Q(s,9*mass**2) for s in scores] == [(p-Q(1,3))**2 for p in rates]
    return checks,len(collapsed)**2,MARK_FRACTION/8,MARK_FRACTION/4


def clique_cell():
    """Two K36 components and 63 groups of 28 signed K5 components."""
    factors = []
    for t in range(35):
        factors.append([(t,35)]+[tuple(sorted(((t+a)%35,(t-a)%35))) for a in range(1,18)])
    positive = {edge for matching in factors[:17] for edge in matching} | set(factors[17][:9])
    negatives = set(combinations(range(36),2))-positive
    assert len(positive) == len(negatives) == 315
    assert len(factors)*18 == len({e for matching in factors for e in matching}) == 630
    plus = iter(sorted(positive))
    minus = iter(sorted(negatives))
    rows = []
    plant = {}
    for group in range(63):
        for loc,(i,j) in enumerate(combinations(range(5),2)):
            p = 1+10*group+loc
            s = 1 if j-i in (1,4) else -1
            a,b = next(plus if s==1 else minus)
            plant[p] = int(s == -1)
            for sign,offset in ((1,631),(-1,667)):
                rows.append((p*sign,s*(offset+a),s*(offset+b)))
                plant[offset+a] = plant[offset+b] = int(sign==1)
            for c in range(28):
                local = 703+5*(28*group+c)
                rows.append((p if c<14 else -p,s*(local+i),s*(local+j)))
                plant[local+i] = plant[local+j] = int(c<14)
    assert literal_score(rows,plant) == 0
    return tuple(rows)


def received_words():
    rows = clique_cell()
    model = ExteriorComponents(rows)
    assert len(rows) == 18900 and len(model.pivots) == 630
    marks = disjoint_pivots(model)
    assert len(marks) >= 9
    enclosures = []
    for take in (1,2):
        law = MarkedPivots(model,marks[:take])
        assert not law.leaks and law.mean == (630-take)*30*H0
        assert (law.mean < len(rows)*CUTOFF) == (take==2)
        enclosures.append(float(law.mean))
    loss,word = law.word()
    assert literal_score(rows,word) == loss <= law.mean
    # Exact fixed-boundary clique minimum from the number of plus spins in the two field groups.
    fixed = min((630+((2*(u+v)-36)**2-36)//2+2*(u-v))//4
                for u,v in product(range(19),repeat=2)) + 63*14*2
    assert fixed > len(rows)*CUTOFF
    assert 324 == max(i*(36-i) for i in range(37)) and Q(1,35)<Q(31,1000)
    rng = Random(233511)
    native = []
    for decorated in (False,True):
        printed = [r for block in print_native(rows,decorated)[2] for r in block]
        received,_ = transformed(printed,rng)
        del printed
        literal,word,returned = physical_marked_word(received,limit=2)
        assert not returned.leaks and returned.mean == 628*30*H0
        assert literal_score(received,word) == literal <= returned.mean < len(rows)*CUTOFF
        native.append((len(received),literal))
    return len(marks),fixed,enclosures,loss,native


if __name__ == "__main__":
    print("exact corners, heterogeneous banks, least strict gaps, critical mark fraction",exact_prices(),flush=True)
    print("signed restrictions, consistent orientations, leaking orientations, complete root draws",
          triangle_restrictions(),flush=True)
    print("replica prices, full signed-word pairs and deficit/deviation thresholds",replica_controls(),flush=True)
    print("greedy marks, fixed reference loss, first two mean prices, old and native words",received_words(),flush=True)
