"""Check literal-vote parity repair, its two basins, and the typed expansion arithmetic."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations,product
from math import comb,prod
from random import Random

from check_parity_scores_at_five_row_junctions import realize_source_word
from odd_bases_on_signed_source_clauses import odd_equation
from signed_literal_votes_on_matching_error_sources import (
    MajorityParityRepair,balanced_layer_corner,linear_type_fixture,switched_corners,typed_configuration)


def literal_loss(rows,word):
    return sum(not any(((word>>(abs(v)-1))&1)==(v>0) for v in row) for row in rows)


def independent_steps():
    # All six sites are tied in their literal votes. Test all tapes separately.
    rows = []
    for i,j,k in product(range(2),repeat=3):
        rows.append(((i+1)*(-1 if j else 1),(j+3)*(-1 if k else 1),(k+5)*(-1 if i else 1)))
    model = MajorityParityRepair(rows)
    class Tape:
        def __init__(self,value):
            self.value = value
            self.i = 0
        def randrange(self,n):
            assert n==2
            bit = (self.value>>self.i)&1
            self.i += 1
            return bit
    equations = [odd_equation(row) for row in rows]
    def failures(x):
        return sum(((x&mask).bit_count()&1)!=rhs for mask,rhs in equations)
    tests = nexts = 0
    for word in range(64):
        tape = Tape(word)
        assert model.literal_vote(tape)==word and tape.i==6
        direct = failures(word)
        legal = [i for i in range(6) if failures(word^(1<<i))<direct]
        for select in legal or [None]:
            class Pick:
                def choice(self,candidates):
                    assert candidates==legal
                    return select
            run = model.visits(Pick(),word)
            state,count,losses = next(run)
            assert state==word and count==direct
            assert losses==tuple(literal_loss(rows,word^s) for s in model.shifts)
            step = next(run,None)
            if select is None:
                assert step is None
            else:
                new,remaining,scored = step
                assert new==word^(1<<select) and remaining==failures(new)<direct
                assert scored==tuple(literal_loss(rows,new^s) for s in model.shifts)
                nexts += 1
            tests += 1
    return tests,nexts


def expectation_bounds():
    tested = 0
    # Four sites in each of the six type subclasses. Count failed triples directly.
    for counts in product(range(5),repeat=6):
        loss = 0
        for typ in range(8):
            indices = [2*j+((typ>>j)&1) for j in range(3)]
            failed = 0
            for parity in (1,2,4,7):
                k = 1
                for j,i in enumerate(indices):
                    k *= counts[i] if (parity>>j)&1 else 4-counts[i]
                failed += k
            loss += (31 if typ.bit_count()%2 else 33)*failed
        d = min(sum(4-c if (g>>(i//2))&1 else c for i,c in enumerate(counts)) for g in (0,3,5,6))
        expectation = F(loss,256*64)
        assert expectation >= F(31*d,96*8)
        avg = [F(4-counts[i]-counts[i+1],4) for i in (0,2,4)]
        diff = [F(counts[i+1]-counts[i],4) for i in (0,2,4)]
        assert 1-2*expectation==avg[0]*avg[1]*avg[2]+diff[0]*diff[1]*diff[2]/32
        tested += 1
    # The support union uses e<3. The Bernoulli comparison conditions on
    # an integer mean in every typed stub column.
    alpha = F(1,1<<16)
    degree = 12288
    assert 4096*3*alpha<F(1,4)
    assert 9/alpha*(4096*3*alpha)**(degree//512)<F(1,2)
    assert 9/alpha*(64*3*alpha)**(1536//8)<F(1,2)
    assert (F(37,93)**2)*F(31,192)>F(1,40)
    assert 9/alpha<2**20 and 1536>40*20
    assert F(255,256)-2*F(31,64)-F(2,degree)>F(1,64)
    assert F(255,256)-F(31,64)-F(1,degree)>F(1,2)
    assert F(127,128)*F(33,64)-F(1,degree)>F(1,2)
    assert (F(127,128)*F(31,64)-F(1,degree))/4-alpha-F(1,64)>F(3,32)
    return tested


def conditioned_columns():
    cases = 0
    for n in range(1,49):
        for k in range(n+1):
            weights = [comb(n,j)*k**j*(n-k)**(n-j) for j in range(n+1)]
            assert weights[k]==max(weights) and (n+1)*weights[k]>=sum(weights)==n**n
            cases += 1
    return cases


def packet_inventory():
    side = 4
    typed = list(typed_configuration(side,1,Random(8941)))
    layer = 24*side
    assert len(typed)==64*layer
    marked_site = {1+j*side+v for j in range(3) for v in range(side//2,side)}
    odd = Counter()
    for k in range(64):
        table = typed[k*layer:(k+1)*layer]
        counts = Counter()
        for row,typ,_ in table:
            assert typ==sum(int(v in marked_site)<<j for j,v in enumerate(row))
            assert typ.bit_count()%2==(k>=33)
            counts.update(row)
            if k>=33:
                odd.update(row)
        assert len(counts)==3*side and set(counts.values())=={24}
    assert set(odd.values())=={31*24}
    return len(typed),64


def rounding_controls():
    rng = Random(992571)
    masks_by_layer = [balanced_layer_corner(int(j>=33),j if j<33 else j-33) for j in range(64)]
    assert Counter(masks_by_layer)=={0:7,1:8,2:8,3:8,4:8,5:8,6:8,7:9}
    counts = 0
    for shares in product(range(9),repeat=3):
        # Each part may choose an arbitrary common probability of flipping its votes.
        loss = sum(prod(n if (h>>i)&1 else 8-n for i,n in enumerate(shares)) for h in masks_by_layer)
        assert loss>=7*8**3
        counts += 1
    assert F(127,128)*F(5,512)-F(1,128)-F(2,12288)>0
    assert F(7,64)-F(1,128)-F(1,12288)-F(1,512)-F(3,32)>F(1,256)
    reports = []
    for family in ("linear","regular layers"):
        if family=="linear":
            half = 67
            typed = list(linear_type_fixture(half,33,31))
            assigned = Counter()
            masks = []
            for _,typ,_ in typed:
                masks.append(balanced_layer_corner(typ.bit_count()%2,assigned[typ]//half))
                assigned[typ] += 1
            errors = match_all_types(typed,half)
        else:
            half = 2
            typed = list(typed_configuration(2*half,8,rng))
            masks = [masks_by_layer[(i//(48*half))%64] for i in range(len(typed))]
            taken = set()
            errors = []
            for e,(row,_,_) in enumerate(typed):
                if not taken.intersection(row):
                    errors.append(e)
                    taken.update(row)
        switch = rng.getrandbits(6*half)
        out = []
        for assignment in (None,masks):
            rows = switched_corners(typed,errors,switch,rng,relative_masks=assignment)
            model = MajorityParityRepair(rows)
            center = model.literal_vote(rng)
            rounded,mean = model.quarter_rounding(center)
            hist = Counter(sum(((center>>(abs(v)-1))&1)==(v>0) for v in row) for row in rows)
            assert mean==sum(F(3**(3-i),64)*v for i,v in hist.items())
            actual = model.ordinary_loss(rounded)
            assert actual<=mean and model.passing_word(rng) is None and model.ordinary_loss(switch)==0
            if assignment is None:
                assert 256*mean<=21*len(rows) and 32*actual<3*len(rows)
            else:
                assert rounded==center and 32*actual>=3*len(rows)
            out.append((str(mean),actual))
        reports.append((family,len(typed),len(errors),out))
    return counts,reports


def exact_rounding_prefixes():
    rows = [(a+1,(-1 if a else 1)*(b+3),(-1 if b^c else 1)*(c+5))
            for a,b,c in product(range(2),repeat=3)]
    model = MajorityParityRepair(rows)
    losses = [literal_loss(rows,word) for word in range(64)]
    checks = 0
    for center in range(64):
        rounded,mean = model.quarter_rounding(center)
        weights = [3**(6-(word^center).bit_count()) for word in range(64)]
        assert mean==F(sum(m*l for m,l in zip(weights,losses)),4**6)
        prefix = 0
        for site in range(6):
            costs = []
            for bit in (0,1):
                trial = prefix|(bit<<site)
                words = range(trial,64,1<<(site+1))
                costs.append(F(sum(weights[w]*losses[w] for w in words),sum(weights[w] for w in words)))
            chosen = (center>>site)&1 if costs[0]==costs[1] else int(costs[1]<costs[0])
            assert ((rounded>>site)&1)==chosen
            prefix |= chosen<<site
            checks += 1
    return checks


def match_all_types(table,half):
    found = Counter()
    chosen = []
    for i,(_,pattern,_) in enumerate(table):
        if pattern in (0,7) and found[pattern]<half:
            found[pattern] += 1
            chosen.append(i)
    assert len({v for i in chosen for v in table[i][0]})==3*len(chosen)==6*half
    return chosen


def finite_sources():
    rng = Random(7415)
    lifts = basins = switches = native = 0
    facts = []
    for half,even,odd in ((17,9,7),(37,17,15),(67,33,31)):
        table = list(linear_type_fixture(half,even,odd))
        n = 6*half
        all_errors = match_all_types(table,half)
        pairs = Counter(pair for row,_,_ in table for pair in combinations(row,2))
        assert max(pairs.values())==1
        marker = sum(1<<i for i in range(n) if (i//half)%2)
        for marked in ([],all_errors[::2],all_errors):
            switch = rng.getrandbits(n)
            rows = switched_corners(table,marked,switch,rng)
            positive = switched_corners(table,marked,switch,rng,plant_votes=True)
            assert [odd_equation(r) for r in rows]==[odd_equation(r) for r in positive]
            good = MajorityParityRepair(positive)
            assert good.passing_word(rng)==switch and good.ordinary_loss(switch)==0
            model = MajorityParityRepair(rows)
            trap = switch^marker
            history = list(model.visits(rng))
            assert len(history)==1 and history[0][0]==trap
            assert model.ordinary_loss(switch)==0 and model.passing_word(rng) is None
            assert all(32*v>=3*len(rows) for v in history[0][2])
            assert max((h&model.syndrome(trap)).bit_count() for h in model.incidences)<=2*odd+1
            assert tuple(literal_loss(rows,trap^g) for g in model.shifts)==history[0][2]
            if marked==all_errors:
                facts.append((n,len(rows),len(marked),history[0][1],history[0][2]))
            if half==37 and marked==all_errors:
                for site in range(n):
                    for root in (switch,trap):
                        run = list(model.visits(rng,root^(1<<site)))
                        assert [a for a,_,_ in run]==[root^(1<<site),root]
                        if root==trap:
                            assert all(32*min(v)>=3*model.size for _,_,v in run)
                        basins += 1
                for _ in range(64):
                    start = switch^sum(1<<i for i in rng.sample(range(n),5))
                    run = list(model.visits(rng,start))
                    assert run[-1][0]==switch
                    assert all(a[1]>b[1] for a,b in zip(run,run[1:]))
                    basins += 1
            if half==17 and marked==all_errors:
                for decorated in (False,True):
                    for word in (switch,*(trap^g for g in model.shifts)):
                        native += realize_source_word(rows,word,decorated)
            # Scramble native row order, literal order and site names.
            names = list(range(1,n+1))
            rng.shuffle(names)
            renamed = [tuple(rng.sample([names[abs(v)-1]*(1 if v>0 else -1) for v in row],3))
                       for row in rows]
            rng.shuffle(renamed)
            fresh = MajorityParityRepair(renamed)
            expected = sum(((trap>>i)&1)<<(v-1) for i,v in enumerate(names))
            result = list(fresh.visits(rng))
            assert len(result)==1 and result[0][0]==expected
            assert sorted(result[0][2])==sorted(history[0][2])
            switches += 1
            lifts += 4
    return facts,switches,lifts,basins,native


if __name__=="__main__":
    print("literal tape/first-move cases and legal flipped edges",*independent_steps(),flush=True)
    print("six-subclass signed expectations",expectation_bounds(),flush=True)
    print("conditioned stub-column modes",conditioned_columns(),flush=True)
    print("typed stub rows and original degree-24 layers",*packet_inventory(),flush=True)
    print("exhaustive word-summed rounding decisions",exact_rounding_prefixes(),flush=True)
    print("part-dependent product biases and actual quarter-rounding outputs",*rounding_controls(),flush=True)
    print("full-matching fixtures, shuffles, kernel scores, basin runs and native rows",*finite_sources(),flush=True)
