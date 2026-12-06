"""Exact pair-parity means, native draws and parity-preserving repairs on both original printers."""

from collections import Counter, defaultdict
from fractions import Fraction
from math import comb
from random import Random

import networkx as nx

from canceling_unobserved_star_components_in_activity_polynomials import indices

from amplifying_a_reversible_program_on_buffered_named_sat_fibers import native_sample
from check_amplified_named_sat_words_from_reversible_preparations import literal_loss, preparation
from check_ordinary_buffered_fiber_on_received_sat_printers import errors_at
from check_recovered_field_faces_and_numbered_annular_sat_words import annulus
from check_sat_loss_at_five_row_junctions import print_native
from native_words_at_the_last_sat_temperature_after_a_private_message import LastCellNativeWords
from recovering_field_faces_for_the_named_planar_sat_reference import face_reference
from repairing_named_parity_fibers_at_the_original_sat_verifier import NativeParityRepair
from shortened_currents_and_sampled_star_equations import native_opposite_word


def bank(signs):
    counts = {(0,0,0):1}
    for a,b in signs:
        out = Counter()
        for (loss,x,y),weight in counts.items():
            for i in (0,1):
                for j in (0,1):
                    out[loss+int(i==a and j==b), x^i, y^j] += weight
        counts = out
    return counts


def conditional_prices():
    mean = sum(Fraction(sum(comb(15,j)*3**(15-j) for j in range(k,16)),4**15)**2 for k in range(1,16))
    effect = Fraction(comb(28,14),4**30)
    rng = Random(21363550)
    for attempt in range(32):
        signs = [(rng.randrange(2),rng.randrange(2)) for _ in range(30)]
        left,right = bank(signs[:15]),bank(signs[15:])
        total,weighted = Counter(),Counter()
        for (a,x,y), n in left.items():
            for (b,u,v), m in right.items():
                total[x^u,y^v] += n*m
                weighted[x^u,y^v] += n*m*min(a,b)
        for (x,y),n in total.items():
            sx = (-1)**((x+sum(a for a,_ in signs))%2)
            sy = (-1)**((y+sum(b for _,b in signs))%2)
            assert n == 1<<58 and Fraction(weighted[x,y],n)==mean+(sx+sy+sx*sy)*effect
    assert mean-effect-Fraction(45,16)>Fraction(46,10000)
    assert (mean-effect)*(1-Fraction(9,65536))>Fraction(45,16)+Fraction(4,1000)
    print("128 exact conditional prices, independent four-state pair sums; mean, effect, worst excess",mean,effect,float(mean-effect-Fraction(45,16)),flush=True)


def switched_vertical_stars(native, masks, h, t):
    # Producer only. The decoding algorithm sees the reprinted literal clauses.
    flip = set()
    for p, row in zip(native.checks.pivots,native.rows,strict=True):
        nodes = [j for j,mask in enumerate(masks) if row&mask]
        if max(nodes)<h*t and nodes[0]//t != nodes[1]//t:
            flip.add(p)
    source = [tuple(-v if abs(v) not in flip else v for v in row) if any(abs(v) in flip for v in row) else row
              for row in native.source]
    rebuilt = [row for block in print_native(source,native.decorated)[2] for row in block]
    Random(219771).shuffle(rebuilt)
    other = LastCellNativeWords(rebuilt)
    assert other.rows==native.rows and other.signs==native.signs and other.sites==native.sites
    return other


def losses_by_pivot(native, full):
    bits = {v: full[abs(native.mapping[v])] ^ int(native.mapping[v]<0) for v in native.sites}
    counts = {p:[0,0] for p in native.checks.pivots}
    for p,a,b in native.checks.model.rows:
        counts[abs(p)][p<0] += (bits[abs(a)]==(a<0) and bits[abs(b)]==(b<0))
    return [min(counts[p]) for p in native.checks.pivots]


def physical(h,t,decorated):
    base,masks = annulus(h,t,1,decorated)
    switched = switched_vertical_stars(base,masks,h,t)
    addresses = list(range(len(base.rows)))
    Random(72813).shuffle(addresses)
    native_scores = []
    for variant,native in enumerate((base,switched)):
        repair = NativeParityRepair(native,addresses,2*t)
        assert native_opposite_word(native.checks) is None
        names = {abs(v) for row in native.printed for v in row}
        frozen = [not (row & ~repair.fiber.pinned) for row in native.rows]
        assert sum(frozen)==6*t and len(native.rows)==t*(2*h+7)+4
        if variant:
            assert all(sum(len(repair.signs[i])==2 for i in range(len(native.sites)) if block>>i&1)>=29
                       for block in repair.free.values())
        stream = []
        for seed in range(3016,3024):
            loss,draw = native_sample(native,addresses,0,2*t,preparation(3,4,True)[0],Random(seed),reference=face_reference)
            best = repair.repair(draw)
            old = repair.canonical(draw)
            assert literal_loss(native.printed,draw,names)==sum(losses_by_pivot(native,draw))==loss
            assert literal_loss(native.printed,best.physical,names)==best.loss
            assert repair.canonical(best.physical)==best.canonical
            assert errors_at(repair.fiber.records,old)==errors_at(repair.fiber.records,best.canonical)
            assert not ((old^best.canonical)&repair.fiber.pinned) and not best.edits%2
            prices = losses_by_pivot(native,best.physical)
            frozen_opt = sum(cost for cost,fix in zip(prices,frozen,strict=True) if fix)
            if variant:
                assert best.method=='opposed' and best.omitted_free_stars<=(h+2 if t%2 else 0)
                assert best.loss<=15*(8*t+2+best.omitted_free_stars)
            else:
                assert best.method=='pure' and best.loss==frozen_opt
            stream.append(old)
            native_scores.append((variant,seed,loss,best.loss,best.edits,best.omitted_free_stars))
        if variant==0:
            originals = stream
        else:
            assert stream==originals
    print("height, circumference, decorated, pivots, microscopic rows, (signed variant,seed,sampled,repair,edits,omissions)",
          h,t,decorated,len(base.rows),len(base.printed),native_scores,flush=True)
    return {v for v,_,a,b,_,_ in native_scores if 16*a>=45*len(base.rows)>16*b}


def worst_frozen(h,t,decorated):
    native,_ = annulus(h,t,1,decorated)
    tool = NativeParityRepair(native, range(len(native.rows)), 2*t)
    components = nx.Graph()
    used = defaultdict(list)
    for p,(u,v) in zip(native.checks.pivots,tool.rosters,strict=True):
        if u not in tool.free and v not in tool.free:
            components.add_edge(u,v)
            used[p] = (u,v)
    pos = {v:i for i,v in enumerate(native.sites)}
    frozen_rows = defaultdict(list)
    for p,a,b in native.checks.model.rows:
        if abs(p) in used:
            frozen_rows[used[abs(p)][0]].append((p,pos[abs(a)],int(a<0),pos[abs(b)],int(b<0)))
    frame = Random(62497).getrandbits(len(native.sites)) & ~tool.fiber.pinned
    trials = 0
    for component in nx.connected_components(components):
        rows = [row for u in component for row in frozen_rows[u]]
        literals = defaultdict(set)
        for _,a,x,b,y in rows:
            literals[a].add(x)
            literals[b].add(y)
        # A constant-sign site is maximally vulnerable at the opposite canonical bit.
        fixed = sum((1-next(iter(bits)))<<v for v,bits in literals.items() if len(bits)==1)
        mixed = [v for v,bits in literals.items() if len(bits)==2]
        assert len(component)==3 and len(mixed)<=3
        best = None
        for choice in range(1<<len(mixed)):
            word = fixed | sum(((choice>>j)&1)<<v for j,v in enumerate(mixed))
            costs = defaultdict(lambda:[0,0])
            for pivot,a,x,b,y in rows:
                costs[abs(pivot)][pivot<0] += ((word>>a)&1)!=x and ((word>>b)&1)!=y
            candidate = sum(map(min,costs.values())), word
            if best is None or candidate>best:
                best = candidate
            trials += 1
        assert best[0]==44
        frame |= best[1]
    _,incoming = native.complete(frame)
    result = tool.repair(incoming)
    assert result.loss==88*t and (16*result.loss<45*len(native.rows))==(h>=13)
    assert literal_loss(native.printed,result.physical,{abs(v) for c in native.printed for v in c})==88*t
    assert not ((result.canonical^frame)&tool.fiber.pinned) and errors_at(tool.fiber.records,result.canonical)==errors_at(tool.fiber.records,frame)
    print("sharp worst fixed frame; height, circumference, decorated, pivots, local assignments, true optimum, cutoff, literal rows",
          h,t,decorated,len(native.rows),trials,result.loss,45*len(native.rows)/16,len(native.printed),flush=True)


if __name__=='__main__':
    conditional_prices()
    crossing = {False:set(), True:set()}
    for height,width in ((3,4),(4,5)):
        for layout in (False,True):
            crossing[layout].update(physical(height,width,layout))
    assert all(v=={0,1} for v in crossing.values())
    for height in (12,13):
        for layout in (False,True):
            worst_frozen(height,14,layout)
