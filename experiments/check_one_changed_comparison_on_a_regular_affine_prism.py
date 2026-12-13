"""One new sign, one-eighth delay and a regular disclosure on both numbered prisms."""

from random import Random
from types import SimpleNamespace

from check_the_syndrome_phase_at_original_prism_signs import (
    COLD_CELL, ComparedPrismReference, MeasuredNativeRepair, NamedParityFiber,
    NumberedCyclicSAT, RepeatedRows, grid_weight, independent_set_print, parity,
    physical_pins, programmed_observations, sector_count, spins, tagged_program,
    triangle_rich_cubic,
)


ROWS = (37, 26, 21, 42, 208, 224, 73, 134)
COLUMNS = tuple(sum(((r>>i)&1)<<j for j,r in enumerate(ROWS)) for i in range(8))
SHAPE = SimpleNamespace(order=8, length=4, t=1)


def syndrome(error):
    return sum(parity(error & row) << i for i,row in enumerate(ROWS))


def file(seed,h):
    return h ^ sum(parity(seed & col) << j for j,col in enumerate(COLUMNS))


def transform(v):
    values = list(v)
    step = 1
    while step < len(v):
        for i in range(len(v)):
            if not i & step:
                a,b = values[i],values[i+step]
                values[i] = a+b
                values[i+step] = a-b
        step *= 2
    return values


def run(decorated):
    assert len(set(ROWS)) == len(set(COLUMNS)) == 8
    assert all(r.bit_count()==3 for r in (*ROWS,*COLUMNS))
    assert [v for v in range(256) if not syndrome(v)] == [0,15,197,202]
    assert len({file(seed,0) for seed in range(256)}) == 64
    # An illegal two-call pair agrees in syndrome and disagrees on the marked sign.
    assert syndrome(3) == syndrome(12) and (3^12)&1
    eta = {syndrome(e): e&1 for e in (0, *(1<<i for i in range(8)))}
    assert len(eta)==9
    job = tagged_program(SHAPE,0)
    rich,_ = triangle_rich_cubic(job.prism)
    case = independent_set_print(rich,decorated,repeats=1,seed=82300+decorated)
    reader = NumberedCyclicSAT(case.native.printed)
    pins = physical_pins(case,case.frame(0,Random(1192)))
    repeats = 2*len(rich)+31
    prices = RepeatedRows(case,repeats)
    template,probe = job.physical(case)
    pos = tuple(30*(len(job.checks)-24+3*i) for i in range(8))
    assert all(set(probe).isdisjoint(pair) for pair,_ in template)
    assert len({v for pair,_ in template for v in pair}) == 2*len(template)
    print("Layout, spins, R, pivots, rows, digest, sign positions",decorated,len(rich),
          repeats,prices.pivots,int(prices.copies.sum()),prices.digest,pos,flush=True)

    def read(obs):
        return sum((obs[p][1]^template[p][1])<<i for i,p in enumerate(pos))

    first = {}
    for seed in range(256):
        first.setdefault(file(seed,0),seed)
    physical = {}
    for w in (*first,*(m^1 for m in first)):
        obs,names = tagged_program(SHAPE,w).physical(case)
        assert names == probe and obs == programmed_observations(template,pos,w)
        physical[w] = read(obs)
        assert physical[w]==w and parity(w&15)==int(w not in first)
    assert len(physical)==128
    # V_h on the idle syndrome creates a uniform seed and discloses the file.
    # Compute D_sigma from the received signs and the first solving seed, then
    # undo the disclosure, the seed Walsh transform and the class phase.
    calibrated = 0
    for h in (0,1):
        for s,mark in eta.items():
            chars = [1-2*parity(s & first[physical[file(x,h)]^h]) for x in range(256)]
            amplitudes = transform(chars)
            for j,u in enumerate(amplitudes):
                relative = u*(1-2*h*eta.get(j,0))
                assert relative == (256*(1-2*h*mark) if j==s else 0)
                calibrated += 1
    print("Signs recovered, relative integer amplitude checks",len(physical),calibrated,flush=True)
    cost = []
    fixed = None
    for h in (0,1):
        w = file(109,h)
        obs = programmed_observations(template,pos,w)
        if fixed is None:
            fixed = obs
        else:
            assert [i for i,(x,y) in enumerate(zip(fixed,obs)) if x!=y]==[pos[0]]
        model = ComparedPrismReference(reader,pins,obs,weight=grid_weight(COLD_CELL)**repeats)
        counts = tuple(sector_count(model,NamedParityFiber(
            reader.native,model.ref,obs+((probe,j),))) for j in (0,1))
        assert counts[h]==job.ground_factor and not counts[1-h]
        named = model.draw(Random(1246+h))
        repair = MeasuredNativeRepair(reader,pins,obs)
        restored = repair.repair(named).word
        assert model.law.energy(spins(model,named))==model.floor
        assert spins(model,restored)==spins(model,named)
        scores = []
        for item in (named,restored):
            literal, bits = reader.native.complete(item)
            assert all(bits[j]==b for j,b in pins.items())
            decoded = tuple((pair,bits[pair[0]]^bits[pair[1]]) for pair,_ in obs)
            assert decoded==obs and read(decoded)==w and bits[probe[0]]^bits[probe[1]]==h
            short,total = prices.price(bits)
            a,b,c = repair.prices.prices(item).actual
            assert short==literal and total==repeats*(a+b)+c
            scores.append(total)
        assert 16*scores[1]<45*prices.pivots
        cost.append(tuple(scores))
        print("Class, file, raw and restored, cutoff numerator over 16", h,w,*scores,
              45*prices.pivots,flush=True)
    return tuple(cost)


if __name__ == "__main__":
    for decorated in (False,True):
        run(decorated)
