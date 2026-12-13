"""Reacquire two exchanged blocks and price actual named words on the one-repeat files."""
from dataclasses import replace
from hashlib import sha256
from random import Random
import sys

import numpy as np

from exchanged_latin_blocks_at_the_prism_marker import small_pair
from exchanged_prism_colors_across_a_growing_torus import ordered_swap
from packed_numbered_prism_three_cycle_inputs import emit, PackedReader, repair
from perfect_matchings_in_received_exact_one_prism_ports import EmptyShore, exact_permanent
from receiving_colored_prism_joins_from_numbered_measurements import ReceivedJoin
from recovering_measured_strips_of_joined_four_terminal_prism_matchings import StripShore
from rotation_covers_for_exchanged_latin_prism_colors import RotationCover, draw_named
from shared_color_completions_at_the_prism_marker import SharedColorTable


def received(reader,pins,obs,tap,seed):
    model = ReceivedJoin(reader,pins,obs,tap)
    table = RotationCover(model.triples,model.marker)
    pair = table.counts(exact_permanent)
    rng = Random(seed)
    word = draw_named(model,rng)
    return model,table,pair,word,rng


def check(reader,pins,obs,tap,program,index):
    inverted = program.inverted
    model,table,pair,word,rng = received(reader,pins,obs,tap,423+index)
    assert len(pins)==560880 and len(obs)==19514
    assert model.program==program and model.inverted==inverted
    assert model.unit==(1<<162)*3**6 and model.fiber.lift_count==1<<161864
    assert pair==((2,1) if not index else ((0,1) if inverted else (1,0)))
    assert SharedColorTable(model.triples,model.marker).counts()==pair
    expected = pair[::-1] if inverted else pair
    scale = model.unit*model.fiber.lift_count
    assert model.floor_counts(pair)==tuple(c*scale for c in expected)
    low,high = model.interval(pair)
    assert low*sum(expected)<=expected[1]<=high*sum(expected)
    assert (high-low)*(1<<100)<1
    for old in [model.law.shore,model.law.shore^((1<<model.law.n)-1)]:
        try:
            StripShore(model.law,old,model.fiber.logical)
        except EmptyShore:
            assert old!=model.shore.old
        except ValueError as e:
            assert old==model.shore.old and str(e)=="a port has more than two nonunary incidences"
        else:
            raise AssertionError("joined strip unexpectedly covered the case")
    print("recovered edge sectors",pair,"XOR sectors",expected,"bit addresses",tap,flush=True)

    def score(w,aligned=False):
        loss,bits = reader.native.complete(w)
        assert all(bits[k]==v for k,v in pins.items())
        assert all(bits[x]^bits[y]==b for (x,y),b in obs)
        xor = int(bits[tap[0]]^bits[tap[1]])
        first,full = reader.native.prices(bits,2*reader.n+31)
        assert loss==first
        if aligned:
            assert 16*full<45*(reader.n*3+(7*reader.n//2)*(2*reader.n+31))
        print("aligned, tap, literal short and grouped registered costs",aligned,xor,first,full,flush=True)
        return xor
    seen = score(word)
    assert expected[seen]
    assert score(repair(reader,model,word),True)==seen
    if expected[1-seen]:
        other = table.sample(rng,1-seen^inverted)
        assert score(model.lift(other,rng))==1-seen
    print("OK",index,inverted,flush=True)


def compare(decorated,inverted):
    pair = ordered_swap(*(t for t,_,_ in small_pair()))
    for index,g in enumerate(pair):
        program = replace(g.program,inverted=inverted)
        rows,pins,obs,tap = emit(program,decorated,24620)
        print("file",index,decorated,inverted,len(rows),sha256(rows).hexdigest(),flush=True)
        if index==0:
            reader = PackedReader(rows)
            frame,query = pins,tap
            first = {(tuple(sorted(p)),b) for p,b in obs}
            assert reader.n==6232 and len(rows)==40508*(750 if decorated else 570)
        else:
            assert np.array_equal(rows,reader.native.printed)
            assert (frame,query)==(pins,tap)
            changed = first-{(tuple(sorted(p)),b) for p,b in obs}
            assert len(changed)==120
        del rows
        check(reader,pins,obs,tap,program,index)


if __name__=="__main__":
    d,b = map(int,sys.argv[1:][-2:])
    compare(bool(d),bool(b))
