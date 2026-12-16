"""Literal exchange choices versus deterministic product auxiliaries."""
from random import Random

from adding_binary_indicators_before_choosing_the_public_bit import rename, relabel
from finding_an_exchange_direction_without_the_two_public_words import candidates, propose
from recovering_a_witness_from_an_unsigned_public_duration import product_gate, ok
from testing_public_exchange_directions_after_hidden_gates import source


def one():
    n,F,W=source(1)
    assert n==23
    for v in (1,2):
        augmented=F+list(product_gate(24,v,9,24))
        raw=[w|(((w>>(v-1)&1)&(w>>8&1))<<23) for w in W]
        assert all(ok(augmented,w) and not ok(augmented,w^(1<<23)) for w in raw)
        for i in range(4):
            rng=Random(i+73)
            chart,R=rename(24,augmented,rng)
            words=[relabel(w,chart) for w in raw]
            assert all(ok(R,w) for w in words)
            for h in (0,1):
                info={}
                assert candidates(24,R,info,depth=h)=={0}
                if h:
                    assert info["schedule"]==[abs(chart[24])]
            # Comparing to fair parity includes the caller's bit count.
            info={}
            c=propose(24,R,Random(113).getrandbits,info)
            assert info["choice"]=="guesses" and c.linear==Random(113).getrandbits(24)
        print(v,"new bits",[w>>23 for w in raw],"four signed controls",flush=True)


if __name__=="__main__":
    one()
