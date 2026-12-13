"""Keep one shuffled service program fixed while changing only the private pins."""
from itertools import product

from check_selector_first_prism_guard_order import (
    First,OrderedPair,active,early,extended,forward,ok,scramble,square)


def check():
    n,rows = active(6,extended(3))
    signed,rename = scramble(n,rows)
    rec = forward(n,signed,True)
    d = OrderedPair(rec)
    rule = d.other.parts[0][1]
    assert isinstance(rule,First)
    assert rule.names=={abs(rename[i]) for i in range(12,21)}
    assert set(d.other.order[:9])==rule.names
    pins_accepted = 0
    for release in product((0,1),repeat=8):
        pins = {abs(rename[i]):v^(rename[i]<0) for i,v in enumerate(release,1)}
        answer = early(rule,pins,8)
        assert bool(answer)==any(release)
        if not answer:
            continue
        word = tuple(answer[i] for i in range(1,n+1))
        original = tuple(word[abs(i)-1]^(i<0) for i in rename[1:])
        assert original[:8]==release and all(ok(c,original) for c in rows)
        assert all(bit or ok(c,original[11:14]) for bit,c in zip(release,square(3)))
        picks = d.g.lift(d.g.complete(word))
        assert (rec.marker in picks)^rec.inverted
        assert all(len({rec.triples[i][j] for i in picks})==len(rec.triples)//3 for j in range(3))
        pins_accepted += 1
    print("fixed labels, lifted assignments, closed prefix",len(rec.triples),pins_accepted,256-pins_accepted)


if __name__=="__main__":
    check()
