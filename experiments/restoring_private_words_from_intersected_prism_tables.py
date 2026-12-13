"""Restore every word when private tables are small; the outer count can be large."""
from itertools import product
from math import prod

import numpy as np

from intersecting_signed_attachments_on_the_same_three_guard_selectors import (
    Joint,JointExtension,SimpleNamespace,pack,parts,solve_gf2,support)
from tripartite_prism_groups_on_a_cubic_torus import (
    affine,one,twins,weights)


def local(block,key,bag):
    inside = tuple(block.local)
    assert support(bag)==set(inside)|set(block.ends)
    expected = set()
    for bits in product((0,1),repeat=len(inside)):
        truth = dict(zip(inside,bits))|dict(zip(block.ends,key))
        if all(any(truth[abs(t)]==(t>0) for t in c) for c in bag):
            expected.add(bits)
    generated = tuple(block.tests[key].inputs())
    assert len(generated)==len(expected) and set(generated)==expected
    return tuple(pack(inside,bits) for bits in generated)


def whole_words(rows,slots,origin,components):
    # Expand the exact Cartesian product on disjoint primary name intervals.
    arr = np.asarray([origin],dtype=np.uint64)
    for choices in components:
        arr = (arr[:,None]|np.asarray(choices,dtype=np.uint64)[None,:]).ravel()
    assert len(arr)==len(np.unique(arr))==prod(map(len,components))
    for c in rows:
        mask = sum(1<<(abs(t)-1) for t in c)
        target = sum(1<<(-t-1) for t in c if t<0)
        assert not np.any((arr&mask)==target)
    assert np.all((arr & slots)==origin)
    return len(arr)


def test(kind):
    n,raw = one() if kind=="one" else twins(kind=="yes")
    g = SimpleNamespace(n=n,clauses=raw)
    accepted = JointExtension(g)
    rule = accepted.parts[0][1]
    assert isinstance(rule,Joint)
    names = tuple(sorted(rule.names))
    _,bags = parts(raw,rule.names)
    data = []
    by_scope = {support(bag)-rule.names:bag for bag in bags}
    assert len(by_scope)==len(rule.blocks)==len(bags)
    for block in rule.blocks:
        bag = by_scope[frozenset(block.local)]
        data.append({key:local(block,key,bag) for key in block.tests})
    assert len(set.union(set(names),*(set(b.local) for b in rule.blocks)))==n
    assert len(names)+sum(len(b.local) for b in rule.blocks)==n
    fee = {}
    expanded = 0
    projected = []
    for bits in product((0,1),repeat=len(names)):
        pins = dict(zip(names,bits))
        if any(not any(pins[abs(t)]==(t>0) for t in c)
               for c in raw if all(abs(t) in pins for t in c)):
            continue
        masses = [value[tuple(pins[x] for x in piece.ends)]
                  for value,piece in zip(data,rule.blocks,strict=True)]
        supported = all(masses)
        witness = accepted.extension(bits)
        assert supported==bool(witness)
        if not supported:
            continue
        assert all(witness[x-1]==pins[x] for x in names)
        fee[bits[:-4]] = prod(map(len,masses))
        projected.append(bits)
        for piece,mask in zip(rule.blocks,masses):
            assert pack(piece.local,[witness[x-1] for x in piece.local]) in mask
        if kind=="one":
            slots = sum(1<<(x-1) for x in names)
            expanded += whole_words(raw,slots,pack(names,bits),masses)
    assert fee==weights(kind)
    if kind=="one":
        assert expanded==4192650
    # For every selector prefix, the acquired order restores one feasible raw word.
    for j in range(len(names)+1):
        for prefix in product((0,1),repeat=j):
            assert bool(accepted.extension(prefix))==any(bits[:j]==prefix for bits in projected)
    print(kind,len(data),len(fee),sum(fee.values()),expanded,flush=True)


if __name__=="__main__":
    for k in ("one","yes","no"):
        test(k)
