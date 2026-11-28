"""Check positive coarse transitions, physical coefficients and the failure of periodic hard resets."""

from fractions import Fraction as F
from itertools import combinations, product
from math import prod
from random import Random

from check_passive_packet_sample import components
from check_physical_gate_graph import body_fixture, holds
from check_xor_output_pin_resets import trace_and_color_probability
from coarse_xor_parent_bridges import CoarsePathStage, CoarseReference, from_coarse_private_clauses
from interior_selector_marginal import W
from known_parent_xor_gas import BITS, DispersedRing, Group
from physical_xor_parent_law import ParentStage
from xor_output_pin_resets import PathReference, PinnedOutputStage


def reference_checks():
    count = marginals = 0
    order = (3,1,4,0,2,5)
    all_words = list(product(BITS,repeat=len(order)))
    for ds in ((24,)*5, (-24,24,-24,24,-24), (2,0,-1,3,-7)):
        for pins in ({}, {3:1}, {0:1,4:0}, {3:0,5:1}):
            path = PathReference(order,ds,F(1,3),pins)
            for spacing in (1,2,4):
                ref = CoarseReference(path,spacing)
                for b in BITS:
                    probabilities = {}
                    for word in all_words:
                        h = dict(zip(order,word))
                        probabilities[word] = mass = ref.probability(b,order,word)
                        correction = prod(1+r*int(word[a]^word[z] == parity) for a,z,parity,r in ref.marks)
                        factor = ref.active_reference_ratio*correction if b else 1
                        raw = 1
                        if any(h[v] != x for v,x in pins.items()):
                            raw = 0
                        elif b:
                            raw = prod(r for i,r in enumerate(path.active_odds) if word[i] != word[i+1])
                        else:
                            raw = path.penalty**sum(word)
                        assert factor*mass == F(raw,path.partition(b))
                        count += 1
                    assert sum(probabilities.values()) == 1
                    for pair in ((0,1),(1,4),(3,5)):
                        ids = tuple(order[i] for i in pair)
                        for bits in product(BITS,repeat=2):
                            p = sum(v for w,v in probabilities.items() if tuple(w[i] for i in pair) == bits)
                            assert p == ref.probability(b,ids,bits)
                            marginals += 1
    return count,marginals


def finite_path(k, rep=1):
    reads, groups, letters = [], [], []
    for v in range(k+1):
        reads.append((v,))
        groups.append(Group("parent",(0,), ((),), (0,)))
        letters.extend([(v,0)]*rep)
    for v in range(k):
        g = len(groups)
        reads.append((v,v+1))
        groups.append(Group("copy",(0,)*5,tuple(product(BITS,repeat=5)),(0,0)))
        letters.extend((g,slot) for slot in range(21) for _ in range(rep))
    groups.extend([Group("reward",(0,),((0,),(1,))), Group("probe",(0,),((),))])
    reads.extend([(),()])
    letters.extend([(len(groups)-2,0)]*rep + [(len(groups)-1,0)])
    ring = DispersedRing(1,groups,letters,len(letters)-1,3,F(2559,2560)**rep,demand_step=1)
    return ParentStage(ring,reads,k+1)


def marked_checks():
    base = finite_path(5)
    observed = PinnedOutputStage(base,{g:0 for g,raw in enumerate(base.base.groups) if raw.kind == "copy"})
    count = splits = 0
    for mask in ({},{4:1}):
        stage = observed.with_parent_pins(mask)
        coarse = CoarsePathStage(stage,1)
        ports = [coarse.port(v) for v in range(len(coarse.owned))]
        marks = list(range(coarse.start_marks,len(ports)))
        n = stage.base.n
        for b in BITS:
            for physical in ((),(n+1,),(n+2,n+9),(n+22,n+65)):
                total = F(0)
                for size in range(len(marks)+1):
                    for opened in combinations(marks,size):
                        occupied = frozenset(physical+opened)
                        value = coarse.activity(b,occupied)
                        total += value
                        pieces = components(ports,occupied)
                        if len(pieces) > 1:
                            assert value == prod(coarse.activity(b,c) for c in pieces)
                            splits += 1
                        count += 1
                assert total*coarse.reference(b) == stage.activity(b,frozenset(physical))*stage.reference(b)
    return count,splits


def normalized_draws():
    rng = Random(12823)
    base = finite_path(3)
    observed = PinnedOutputStage(base,{g:0 for g,raw in enumerate(base.base.groups) if raw.kind == "copy"})
    coarse = CoarsePathStage(observed,2)
    total = sum(observed.with_parent_pins(dict(enumerate(h))).exact_count() for h in product(BITS,repeat=4))
    assert coarse.count_interval(F(1,4)) == (total,total)
    draw = coarse.prepare_sampler()
    for _ in range(4):
        h = draw(rng)
        ring = coarse.fixed_parents(h)
        completion = ring.prepare_sampler()(rng)
        trace, probability = trace_and_color_probability(ring,completion)
        expected = F(trace,total)*probability
        assert coarse.atom_probability(h,completion,F(1,5)) == (expected,expected)
        assert all(completion[1][g][0] == 0 for g in observed.observations)
    return 4


def retained_spans():
    source = finite_path(9)
    observed = PinnedOutputStage(source,{g:0 for g,raw in enumerate(source.base.groups) if raw.kind == "copy"})
    stage = CoarsePathStage(observed,3)
    # The tighter exact envelope makes it practical to force a tiny-probability mark in this check.
    stage.mark_rate = max(r for _,_,_,r in stage.reference_path.marks)
    physical = frozenset((stage.base.n+1,))
    distant_mark = frozenset((stage.start_marks+2,))
    rng = Random(7253)
    for _ in range(20):
        records = []
        for c in (physical,distant_mark):
            record = None
            while record is None:
                record = stage.trial(1,c,rng)
            records.append(record)
        first, other = records
        assert set(first) == {0,1,2,3} and set(other) == {6,9} and other[6] == other[9]
        retained = first | other
        completed = stage.reference_path.fill(1,retained,rng)
        assert all(completed[v] == x for v,x in retained.items())
    return 20


def printed_check():
    edges = [(v,v+1) for v in range(3) for _ in range(24)]
    rows, outputs, _ = body_fixture(4,edges,None,1,1,72368)
    all_zero = dict.fromkeys(outputs,0)
    body = from_coarse_private_clauses(rows,3,15,all_zero,spacing=1,demand_step=1)
    stage = body.stage
    raw = PinnedOutputStage(stage.source,stage.observations)
    n = stage.base.n
    marks = range(stage.start_marks, len(stage.owned))
    tests = 0
    for b in BITS:
        for physical in ((0,), (2,n+43), (n+50,n+321)):
            total = 0
            for size in range(len(marks)+1):
                for opened in combinations(marks,size):
                    total += stage.activity(b,frozenset(physical+opened))
                    tests += 1
            reconstructed = total*stage.reference_path.active_reference_ratio if b else total
            assert reconstructed == raw.activity(b,frozenset(physical))
    rng = Random(73124)
    h = tuple(rng.randrange(2) for _ in body.parent_ids)
    fixed = stage.fixed_parents(h)
    tau = tuple(rng.randrange(2) for _ in range(n))
    work = tuple(rng.choice(g.words) for g in fixed.groups)
    bits,_ = body.named_draw(h,(tau,work,()))
    assert not any(bits[v] for v in all_zero)
    truth = [g.controls(tau,w) for g,w in zip(fixed.groups,work)]
    for row,(g,j) in zip(rows,fixed.letters):
        assert holds(row,bits) == truth[g][j]
    cached = {}
    for v, a in enumerate(stage.owned):
        owners = frozenset(a)
        if owners not in cached:
            zone = frozenset().union(*(stage.zones[i] for i in owners))
            sel = sum(i < n for i in zone)
            marks = sum(i >= stage.start_marks for i in zone)
            cached[owners] = zone,sel,len(zone)-sel-marks,marks
        zone,sel,spacers,marks_count = cached[owners]
        exterior = ((stage.base.ports[v] if v < stage.start_marks else frozenset())|{v})-zone
        assert sel + sum(i<n for i in exterior) <= 985
        assert spacers + sum(n<=i<stage.start_marks for i in exterior) <= 8088+84
        assert marks_count + sum(i>=stage.start_marks for i in exterior) <= 8
    return tests,len(rows),len(stage.owned)


def hard_reset_checks():
    tests = 0
    for penalty in (F(1,3),F(3,4)):
        r = (2*penalty/(1+penalty**2))**24
        alpha = (1-r)/(1+r)
        for n in range(3,10):
            selected = [i for i in range(n) if i % 4 in (1,2)]
            pair_count = len(selected)//2
            law = {w: F(1,2)*r**sum(i!=j for i,j in zip(w,w[1:]))/(1+r)**(n-1)
                   for w in product(BITS,repeat=n)}
            assert sum(law.values()) == 1
            endpoint = sum(p*penalty**(w[0]+w[-1]) for w,p in law.items())
            assert 4*endpoint == (1+penalty)**2+(1-penalty)**2*alpha**(n-1)
            actual = sum(p*penalty**sum(w[i] for i in selected) for w,p in law.items())
            independent = ((1+penalty)/2)**len(selected)
            assert actual >= independent*(1+((1-penalty)/(1+penalty))**2*alpha)**pair_count
            tests += 1
    # A legal smaller spacer leaves a physical-rate upper bound on every proposed interval length.
    upper = F(W**2 * 10**10, 8*504*3)
    assert upper < 10**12 and 1-2*upper*F(1,2**2280) > F(1,17)
    # B <= 9 lambda^-24 and J=80 give the small selector contribution throughout the allowed lambda range.
    assert F(17,2**(96*27)) + F(968*9,2**(96*3)) < F(1,64)
    return tests


if __name__ == "__main__":
    words, marginals = reference_checks()
    print(f"{words} original parent weights and {marginals} conditional bridge marginals.",flush=True)
    tests, splits = marked_checks()
    print(f"{tests} physical and coarse marked coefficients, including {splits} disconnected factorizations.",flush=True)
    atoms = normalized_draws()
    printed, letters, zones = printed_check()
    print(f"{atoms} fully normalized microscopic atoms, {printed} mixed-support terms, {letters} printed controls, {zones} neighborhoods.")
    print(f"{retained_spans()} independent component records restored their unused conditional interiors.")
    print(f"{hard_reset_checks()} exact long-run defect comparisons and both compiler-parameter regimes passed.")
