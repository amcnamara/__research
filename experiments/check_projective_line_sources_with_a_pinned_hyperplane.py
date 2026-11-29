"""Exhaust hyperplane pin frames, cold proposal atoms, signed native drawings and coarse means."""

from collections import Counter
from fractions import Fraction as Q
from random import Random

from check_affine_xor_path_evidence import direct_loss
from check_recovering_signed_five_row_paths import scramble
from check_sampling_signed_projective_line_quartets import Choices
from check_sat_loss_at_five_row_junctions import print_native
from dual_channel_decoding_for_an_affine_bank_of_ors import walsh
from programming_cuts_with_projective_point_pins import PinnedCut
from projective_line_native_profiles import ProjectiveLines
from projective_line_sources_with_a_pinned_hyperplane import HyperplanePoints


class Trial(Choices):
    def choice(self, values):
        return values[self.randrange(len(values))]


def full_plane_exhaustion():
    g = ProjectiveLines(4)
    rows = g.raw_rows()
    spectra = Counter()
    checked = certificates = 0
    for frame in range(128):
        values = {v:frame>>(v-1)&1 for v in range(1,8)}
        model = HyperplanePoints(rows,values,t=Q(1,100))
        spectra[model.gap] += 1
        inside = sum(sum(values[v] for v in line)%2 for line in g.lines if max(line)<8)
        losses = []
        for word in range(256):
            coeff = walsh([1-2*(word>>i&1) for i in range(8)])
            score = sum(v*c*c for v,c in zip(model.eigenvalues,coeff))
            cost = inside+(2*8*28-score)//(4*8)
            assert cost==model.loss(word)
            losses.append(cost)
            checked += 1
        best = min(losses)
        assert model.minimum==best and direct_loss(rows,model.minimum_word())==best
        if model.gap:
            assert len(model.centers)==2
            for word,loss in enumerate(losses):
                j = min((word^c).bit_count() for c in model.centers)
                assert 8*(loss-best)>=model.gap*j*(8-j)
                certificates += 1
    return dict(spectra),checked,certificates


def exact_cold_law_and_frames():
    rng = Random(1729)
    g = ProjectiveLines(4)
    raw_gauge = 31909
    rows = g.raw_rows(g.syndrome(raw_gauge))
    atoms = scores = draws = 0
    for dec in (False,True):
        # After undoing the gauge, this is a one-error plane and two aligned odd pins.
        values = {v:(raw_gauge>>(v-1)&1)^int(v==5) for v in list(range(1,8))+[10,13]}
        model = HyperplanePoints(rows,values,dec,Q(1,10000))
        h,den = model._envelope()
        assert len(model.centers)==2 and sum(model._compatible(c) for c in model.centers)==1
        census = Counter()
        for center_id,c in enumerate(model.centers):
            for mask in range(1<<8):
                j = mask.bit_count()
                word = c^mask
                rng_script = Trial([center_id]+[1-(mask>>i&1) for i in range(8)])
                result = model._try_word(h,den,rng_script)
                if not model._owns(c,mask) or not model._compatible(word):
                    assert result is None
                    continue
                assert result==word
                excess = model.loss(word)-model.minimum
                accept = model.ratio**excess*den**j
                assert 0 < accept <= 1 and accept*Q(1,den**j)==model.ratio**excess
                census[excess] += 1
                atoms += 1
        assert sum(census.values())==64
        z = 2*model.good**model.lines*model.ratio**model.minimum*sum(n*model.ratio**j for j,n in census.items())
        for eps in (Q(1,8),Q(1,50000)):
            lo = model.relative_partition(eps)
            assert lo<=z<=(1+eps)*lo
        physical,rename = scramble(rows,dec,rng)
        observed = {abs(rename(v)):b ^ (rename(v)<0) for v,b in values.items()}
        cold = HyperplanePoints.from_printed(physical,observed)
        for i in range(4):
            full = cold.minimum_word() if i==0 else cold.sample_exact(rng)
            assert all(full[v]==b for v,b in observed.items())
            assert set(full)=={abs(v) for row in physical for v in row}
            value = direct_loss(physical,full)
            assert value>=cold.minimum and (i or value==cold.minimum)
            scores += len(physical)
            draws += i!=0
        flat = HyperplanePoints.from_printed(physical,observed,1)
        full = flat.sample_exact(rng)
        assert flat.relative_partition(Q(1,7)) == 1 << (len(full)-len(observed))
        assert flat.normalized_mean(Q(1,100))==Q(1,8)
    return atoms,scores,draws


def extra_pin_estimation():
    rng = Random(1236)
    g = ProjectiveLines(4)
    budgets = (Q(1,10),Q(4),Q(16),Q(64))
    tests = active = changed = 0
    for trial in range(75):
        pins = {v:rng.randrange(2) for v in range(1,8)}
        for p in rng.sample(range(8,16),rng.randrange(1,7)):
            pins[p] = rng.randrange(2)
        model = HyperplanePoints(g.raw_rows(),pins,trial%2==1,Q(1,2))
        counts = Counter(model.loss(w) for w in range(256) if model._compatible(w))
        best = min(counts)
        weights = {j:n*model.ratio**(j-best) for j,n in counts.items()}
        exact_raw = sum(j*v for j,v in weights.items())/sum(weights.values())
        exact_mean = (model.lines*model.mean_good+model.contrast*exact_raw)/model.physical_rows
        for budget in budgets:
            word = model.approximate_junction(budget)
            assert model._compatible(word) and best <= model.loss(word) <= best+budget
            changed += model.loss(word)>best
            active += model.attaining is None
            tests += 1
        for eps in (Q(1,100),Q(1,10000)):
            assert abs(model.normalized_mean(eps)-exact_mean)<=eps
    hard = PinnedCut(3,[(0,1),(1,2),(0,2)])
    at = HyperplanePoints(hard.geometry.raw_rows(),hard.pins)
    assert at.attaining is None
    witness = at.approximate_word(64)
    missed = direct_loss(hard.geometry.raw_rows(),witness)-240
    assert 0<=missed<=64
    eps = Q(1,1000)
    estimate = at.normalized_mean(eps)
    bottom = (at.lines*at.mean_good+at.contrast*240)/at.physical_rows
    top = bottom+at.contrast*Q(24,244)/at.physical_rows
    assert max(abs(estimate-bottom),abs(estimate-top))<=eps
    return tests,active,changed,missed


def growing_distant_pins():
    rng = Random(88413)
    results = []
    for s,dec in ((6,False),(7,True)):
        g = ProjectiveLines(s)
        n = g.order//2
        gauge = rng.getrandbits(g.points)
        rows = g.raw_rows(g.syndrome(gauge))
        flipped = set(rng.sample(range(1,n),n//8))
        pinned = set(range(1,n)) | set(range(n,g.order,5))
        pins = {v:(gauge>>(v-1)&1)^int(v in flipped) for v in pinned}
        model = HyperplanePoints(rows,pins,dec)
        assert model.gap>=n//2 and model._envelope()[1]==1 << n
        near = min(sum((gauge^b)>>(v-1)&1 != pins[v] for v in range(1,n)) for b in g.linear)
        assert near==n//8
        _,_,blocks = print_native(rows,dec)
        for i,full in enumerate((model.minimum_word(),model.sample_exact(rng))):
            assert all(full[v]==b for v,b in pins.items())
            loss = sum(direct_loss(block,full) for block in blocks)
            assert loss>=model.minimum and (i or loss==model.minimum)
        results.append((g.points,near,model.gap,model.minimum,2*sum(map(len,blocks))))
    return results


if __name__ == "__main__":
    print("all hyperplane tables, literal losses and spectral defect certificates",full_plane_exhaustion(),flush=True)
    print("scripted conditional atoms, microscopic rows and received full draws",exact_cold_law_and_frames(),flush=True)
    print("extra-pin estimates, noncharacter trials, positive errors and triangle control",extra_pin_estimation(),flush=True)
    print("growing pin distance, measured spectral gaps, minima and microscopic rows",growing_distant_pins(),flush=True)
