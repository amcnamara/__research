"""Check pin removal on raw signed lines, actual unpinned clauses and two microscopic printers."""

from collections import Counter
from fractions import Fraction as Q
from itertools import product
from random import Random

from check_affine_xor_path_evidence import direct_loss
from check_recovering_signed_five_row_paths import canonical_rows
from collinear_ports_in_projective_quartet_assemblies import MarkedLineTransfer
from programming_cuts_with_projective_point_pins import PinnedCut
from projective_line_native_profiles import ProjectiveLines
from removing_all_pins_from_a_projective_cut_source import ExteriorProjectivePrint
from sampling_signed_projective_line_quartets import complete_minimum_source_word


def thin_and_finite():
    core = ProjectiveLines(2)
    records = []
    for pins in ({1:1},{1:1,2:1},{1:1,2:0,3:0}):
        model = ExteriorProjectivePrint(core,pins,4)
        actual,good = Counter(),Counter()
        for w in range(1<<15):
            fixed,relative,j,k = model.repair(w)
            e = model.loss(w)
            assert model.loss(fixed)==model.constant+core.syndrome(relative).bit_count()
            if j==k==0:
                good[e] += 1
            actual[e] += 1
        exact = Counter()
        for x in range(1<<core.points):
            if x&model.pin_mask==model.pin_bits:
                exact[model.constant+core.syndrome(x).bit_count()] += model.order
        assert exact==good and min(actual)==min(good) and actual[min(actual)]==good[min(good)]
        for odds in (Q(1,2),Q(3,7),Q(1,100)):
            z = sum(n*odds**e for e,n in actual.items())
            inside = sum(n*odds**e for e,n in good.items())
            ideal = sum(odds**core.syndrome(x).bit_count() for x in range(1<<core.points)
                        if x&model.pin_mask==model.pin_bits)
            assert 0 < inside < z and inside==model.order*odds**model.constant*ideal
        records.append((model.constant,min(actual),actual[min(actual)],sum(actual.values())))
    # A genuine thin exterior can change the optimum.
    thin = ExteriorProjectivePrint(ProjectiveLines(3),{4:0},2)
    lowest = min(thin.loss(w) for w in range(32768))
    assert thin.constant==12 and thin.loss(2295)==lowest==4
    return records,(thin.constant,lowest)


def calibrated_pins():
    rng = Random(331)
    core = ProjectiveLines(2)
    model = ExteriorProjectivePrint(core,{1:1},32,core_signs=1)
    relative = 1
    word = model.good_word(relative,36)
    true = model.constant
    assert model.loss(word)==true
    repairs = 0
    for _ in range(1200):
        changed = word
        points = rng.sample(range(core.order,model.order),rng.randrange(18))
        for a in points:
            changed ^= 1 << (a-1)
        k = rng.randrange(2)
        changed ^= k
        fixed,got,j,pin_edits = model.repair(changed)
        assert fixed==word and got==relative and (j,pin_edits)==(len(points),k)
        assert model.loss(changed)-true>=model.exterior_price*j+model.pin_price*k
        repairs += 1
    sources = {a:word>>(a-1)&1 for a in range(1,model.order)}
    rows = tuple(model.raw_rows())
    assert len(rows)==4*model.line_count and direct_loss(rows,sources)==true
    physical = 0
    for dec in (False,True):
        full = complete_minimum_source_word(rows,dec,sources)
        assert direct_loss(canonical_rows(rows,dec),full)==true
        physical += len(rows)*(19+6*int(dec))
    joined = model.minimum_joined_sources(word)
    assert direct_loss(model.raw_rows(joined=True),joined)==7*true
    return repairs,len(rows),physical,model.line_count*140,true


def cut_instances():
    transfers = {dec:MarkedLineTransfer(4,dec) for dec in (False,True)}
    results = []
    verified = 0
    for q,edges in ((2,[(0,1)]),(3,[(0,1),(1,2)]),(3,[(0,1),(1,2),(0,2)])):
        cut = PinnedCut(q,edges)
        model = ExteriorProjectivePrint(cut.geometry,cut.pins)
        best = max(cut.cut_size(bits) for bits in product((0,1),repeat=q))
        cuts = [bits for bits in product((0,1),repeat=q) if cut.cut_size(bits)==best]
        raw = cut.coherent(cuts[0])
        optimum = model.constant+cut.baseline_loss-cut.length**2*best
        ground = model.good_word(raw,5)
        alternate = model.good_word(cut.coherent(tuple(1-b for b in cuts[0])),5)
        assert 0 < (ground^alternate).bit_count() < model.order//2
        baseline = model.good_word(cut.baseline,5)
        disturbed = ground^(1 << (model.core.order+2))^(1 << (next(iter(cut.pins))-1))
        words = (ground,alternate,baseline,disturbed)
        points = [[0]+[w>>(a-1)&1 for a in range(1,model.order)] for w in words]
        losses = [0]*len(words)
        checks = 0
        incident = Counter()
        for (a,b,c),sign in model.signed_lines():
            for i,values in enumerate(points):
                bad = values[a]^values[b]^values[c]^sign
                losses[i] += bad
                if i==0 and bad:
                    incident.update((a,b,c))
            checks += 1
        assert checks==model.line_count and losses[:3]==[optimum,optimum,model.constant+cut.baseline_loss]
        fixed,decoded,j,k = model.repair(disturbed)
        assert fixed==ground and (j,k)==(1,1) and cut.cut_size(cut.round_cut(decoded))==best
        assert losses[3]-optimum>=model.exterior_price+model.pin_price
        assert all(incident[p]>=model.mixed_per_site//2 for p in model.balance)
        assert 12*max(incident.values())>model.order-4
        assert Q(losses[2],model.line_count)<=Q(2*model.core.order,model.order)
        verified += checks*len(words)
        for dec in (False,True):
            _,u,_,contrast,_ = cut.physical_parameters(dec)
            joined = transfers[dec]
            for odds,response,min_log in ((u,contrast,244),(joined.ratio,joined.mean[1]-joined.mean[0],1600)):
                assert odds< Q(1,1<<min_log)
                assert model.order**3*64 < 1 << (min_log*(model.order//12))
                assert cut.vertices*cut.length+3 < min_log*cut.length**2
                bound = Q(cut.vertices*cut.length,min_log)+Q(1,64)
                for drift in (0,bound):
                    for sign in (-1,1):
                        estimate = response*(optimum+drift)+sign*response*cut.length**2/4
                        recovered = round((model.constant+cut.baseline_loss-estimate/response)/cut.length**2)
                        assert recovered==best
        results.append((q,len(edges),model.points,best,optimum,losses[2],model.line_count))
    return results,verified


if __name__=="__main__":
    print("three exact zero-pin histograms and a thin-shell failed optimum",thin_and_finite(),flush=True)
    print("repaired defects, actual ordinary rows, microscopic rows, joined rows, optimum",calibrated_pins(),flush=True)
    print("actual MaxCut geometries, unpinned optima and signed-line evaluations",cut_instances(),flush=True)
