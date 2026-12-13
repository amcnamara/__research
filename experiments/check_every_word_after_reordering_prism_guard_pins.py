"""Compare full enumeration with literal fibers and the original primary ordering."""
from collections import Counter
from itertools import chain,product
from types import SimpleNamespace

from private_release_cells_at_the_prism_marker import (
    First,OrderedExtension,canonical,ok,small)


def check():
    n,rows = small("release")
    engine = OrderedExtension(SimpleNamespace(n=n,clauses=rows))
    assert isinstance(engine.parts[0][1],First)
    assert engine.order==(3,4,5,6,7,8,1,2)+tuple(range(9,n+1))
    truth = canonical("release")
    full = {prefix+tuple(chain.from_iterable(blocks))
            for prefix,groups in truth.items() for blocks in product(*groups)}
    assert len(full)==8879
    assert all(all(ok(c,w) for c in rows) for w in full)
    packed = sorted(full,key=lambda w:tuple(w[x-1] for x in engine.order))
    assert tuple(engine.inputs())==tuple(packed)
    visits = Counter()
    live = {tuple(w[i-1] for i in engine.order[:j]) for w in packed for j in range(9)}
    for j in range(9):
        for prefix in product((0,1),repeat=j):
            w = engine.extension(prefix)
            assert (w is not None)==(prefix in live)
            if w is not None:
                assert w in full and tuple(w[x-1] for x in engine.order[:j])==prefix
            visits[bool(w)] += 1
    print("selector settings, early pin patterns, complete words, prefix yes/no",
          len({w[2:8] for w in full}),len(truth),len(full),visits[True],visits[False])


if __name__=="__main__":
    check()
