"""Compare every printed privately named value to the original full integer lift."""
from itertools import product
from random import Random

from gaussian_witnesses_on_signed_ordinary_triples import (
    _packed_lift_named_word, lift_named_word, loss,
)
from check_sat_loss_at_five_row_junctions import print_native


def check():
    rng = Random(124881)
    instances = words = 0
    for dec in (False,True):
        for names in ((1,2,3),(7,18,9503)):
            rows = [tuple(x*s for x,s in zip(names,sign)) for sign in product((1,-1),repeat=3)]
            for bits in product((0,1),repeat=3):
                raw = dict(zip(names,bits))
                old = _packed_lift_named_word(rows,raw,dec)
                new = lift_named_word(rows,raw,dec)
                assert tuple(new.items())==tuple(old.items())
                assert sum(loss(block,new) for block in print_native(rows,dec)[2])==1
                instances += 1
                words += len(new)
        for i in range(80):
            sites = rng.sample(range(1,9200),rng.randint(3,64))
            raw = {v:rng.getrandbits(1) for v in sites}
            rows = [tuple(a*rng.choice((1,-1)) for a in rng.sample(sites,3))
                    for _ in range(rng.randint(1,280))]
            if i%9==0:
                raw[9400]=1
            old = _packed_lift_named_word(rows,raw,dec)
            new = lift_named_word(rows,raw,dec)
            assert tuple(new.items())==tuple(old.items())
            if max(raw)==max(abs(a) for row in rows for a in row):
                assert sum(loss(block,new) for block in print_native(rows,dec)[2])==loss(rows,raw)
            instances += 1
            words += len(new)
    print("full ordered maps",instances,"coordinates",words)


if __name__=="__main__":
    check()
