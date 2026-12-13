"""Start with decoded bundles and shuffled disjoint pairs, sample the entire exterior."""
from random import Random

import numpy as np

from check_distant_marker_switch_with_the_measured_prism_bundles import carrier
from counting_prism_rotations_along_the_received_pair_cycle import (
    CycleCensus,draw_from_received_join)
from one_cycle_of_paired_contacts_with_buffered_prism_flags import (
    CycleContacts,probe,toy,transposition)
from receiving_colored_prism_joins_from_numbered_measurements import ReceivedJoin


def test(size,inverted):
    previous = None
    for active in (True,False):
        h = transposition(4) if size==9 else toy().contacts
        if not active:
            h = CycleContacts.shift(size)
        p = probe(h,inverted).program
        job,reader,obs,tap = carrier(p)
        rec = ReceivedJoin(reader,{},obs,tap)
        c = CycleCensus(rec.triples,rec.marker)
        assert rec.unit==job.ground_factor and rec.inverted==inverted
        assert rec.program==p and c.peak<=64
        if previous is not None:
            old,oldtap = previous
            assert tap==oldtap
            assert sum(a!=b for a,b in zip(obs,old,strict=True))=={9:240,21:1800}[size]
            assert all(u[1]==v[1] and a==b for (u,a),(v,b) in zip(obs,old,strict=True))
        previous = obs,tap
        n = rec.law.N
        assert rec.fiber.lift_count==1<<(29*(n-len(job.checks))-14)
        weights = rec.floor_counts(c.counts)
        scale = rec.unit*rec.fiber.lift_count
        odds = tuple(z//scale for z in weights)
        want = (2,3) if size==9 else (25,108) if inverted else (37,96)
        assert odds==(want if active else (1,0))
        q = rec.law.q
        # Cross-multiply the thermal allowance. Reducing both endpoints to
        # lowest terms here would compute unrelated multi-million-bit GCDs.
        upper = rec.fiber.lift_count * rec.fiber.logical_count
        assert (upper<<2000)*q.numerator < sum(weights)*q.denominator
        rng = Random(6883)
        bits = []
        for bit in ([0,1,None] if active else [0,None]):
            word = (draw_from_received_join(rec,rng) if bit is None else
                    rec.lift(c.draw(rng,bit=bit^inverted),rng))
            binary = np.frombuffer(word.to_bytes((30*n+7)//8,"little"),dtype=np.uint8)
            names = 1^np.unpackbits(binary,bitorder="little")[:30*n]
            assert all(names[x-1]^names[y-1]==b for (x,y),b in obs)
            x,y = (int(names[u-1]) for u in tap)
            assert bit is None or bit==x^y
            parities = names.reshape(n,30).sum(axis=1)%2
            w = int.from_bytes(np.packbits(parities,bitorder="little").tobytes(),"little")
            assert rec.law.energy(w)==rec.law.floor
            bits.append((x,y))
        print("cells",2*size,"invert",inverted,"tap",tap,"counts",odds,
              "width/peak",c.width,c.peak,"named",bits,flush=True)
        del reader,rec


if __name__=="__main__":
    for size in (9,21):
        for invert in (False,True):
            test(size,invert)
