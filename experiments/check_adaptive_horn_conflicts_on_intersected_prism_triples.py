"""Check adaptive local conflicts, including every necessary omitted selector pattern."""
from collections import Counter
from itertools import product

from a_common_horn_orientation_on_many_prism_selectors import Interior,hit,orientation
from check_horn_search_across_many_prism_selectors import learn
from check_two_selector_boundaries_in_a_prism_guard import scramble
from intersecting_signed_attachments_on_the_same_three_guard_selectors import (
    Joint,pack,parts,solve_gf2)
from tripartite_prism_groups_on_a_cubic_torus import affine,torus


def test(s,bad):
    n,eqs = torus(s,bad)
    N,f = affine(n,eqs)
    clauses,labels = scramble(N,f)
    rule = Joint(clauses)
    names = rule.names
    short,bags = parts(clauses,names)
    local = [Interior(bag,names) for bag in bags]
    settings = [None,0,1]
    if not bad:
        # Grant a successful orientation if a full selector word is given.
        oriented = {abs(x):int(x<0) for x in labels[1:n+5]}
        assert set(oriented)==names
        settings.append(oriented)
    for mode in settings:
        high = mode if mode is None or isinstance(mode,dict) else dict.fromkeys(names,mode)
        code,changes,seen = learn(names,short,local,{},True,start=high)
        assert code=="decline" or (not bad and code=="solved")
        if isinstance(mode,dict):
            assert code=="solved"
        print("side, bad, high, resets, learned, status",s,bad,
              "granted" if isinstance(mode,dict) else mode,changes,len(seen),code,flush=True)
    assert len(rule.blocks)==len(bags)
    assert all(set(b.local)=={abs(x) for row in bag for x in row}-names
               for b,bag in zip(rule.blocks,bags,strict=True))
    if not bad:
        return

    # The sign of every excluded corner is necessary. Drop only the private
    # attachments excluding that corner, retaining every other original row.
    missing = Counter()
    tables = [b.feasible({}) for b in rule.blocks]
    for ends,table in rule.groups.items():
        mask = pack(ends,(1,1,1))
        assert len(table)==4
        original = [row for row in rule.rows if row[0]!=mask]
        assert len(original)+1==len(rule.rows)
        absent = [w for w in product((0,1),repeat=3) if w not in table]
        assert orientation(names,[tuple(-x if b else x for x,b in zip(ends,w))
                                  for w in absent]) is None
        for w in absent:
            value = solve_gf2(original+[(1<<(x-1),v) for x,v in zip(ends,w)])
            assert value is not None
            chosen = {x:(value>>(x-1))&1 for x in names}
            lost = 0
            assert all(hit(c,chosen) for c in short)
            for t,b,bag in zip(tables,rule.blocks,bags,strict=True):
                key = tuple(chosen[x] for x in b.ends)
                if key not in t:
                    assert b.ends==ends and key==w
                    lost += 1
                else:
                    chosen.update(t[key])
                    assert all(hit(c,chosen) for c in bag)
            missing[lost] += 1
    v = 2*s**2
    assert missing=={1:3*v,2:v}
    print("repaired after removing single and repeated corners",dict(sorted(missing.items())))


if __name__=="__main__":
    for size in (3,4):
        for faulty in (False,True):
            test(size,faulty)
