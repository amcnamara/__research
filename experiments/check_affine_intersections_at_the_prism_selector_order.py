"""Boundary refusal checks and complete small Boolean relation audit."""
from itertools import product,combinations
from types import SimpleNamespace

from intersecting_signed_attachments_on_the_same_three_guard_selectors import (
    compile_checks,equations,intersect,pack,restrict_groups,solve_gf2,
    Joint,JointExtension,OrderedExtension,OrderedPair,JointPair)
from tripartite_prism_groups_on_a_cubic_torus import (
    affine,branch_measure,build,forward,one,signs,twins)


def all_relations():
    seen = passed = 0
    for k in range(4):
        ends = (2,7,12)[:k]
        cube = list(product((0,1),repeat=k))
        for mask in range(1<<len(cube)):
            seen += 1
            images = {x for i,x in enumerate(cube) if (mask>>i)&1}
            try:
                rows = equations(ends,images)
            except ValueError as err:
                assert "nonaffine" in str(err)
                assert any(tuple(i^j^h for i,j,h in zip(*triple)) not in images
                           for triple in combinations(images,3))
            else:
                passed += 1
                for x in cube:
                    fixed = [(1<<(v-1),b) for v,b in zip(ends,x)]
                    assert (solve_gf2(rows+fixed) is not None)==(x in images)
    print("all small tables, including empty, certified affine or empty",seen,passed,flush=True)
    assert seen==278

    ends = (2,7,12)
    tables = [{x for j,x in enumerate(cube) if (mask>>j)&1} for mask in range(256)]
    for a,b in product(tables,repeat=2):
        groups = {}
        intersect(groups,ends,a)
        intersect(groups,ends,b)
        intersect(groups,ends,a)
        assert groups[ends]==a&b
    print("pairs of ternary tables with repetition",len(tables)**2,flush=True)


def no_mixture():
    # Once 3 and 4 are forced, two otherwise independent ternary tables reduce
    # to the same pair of ends with opposite forbidden corners.
    cube = set(product((0,1),repeat=3))
    groups = {(1,2,3):cube-{(0,0,0)},(1,2,4):cube-{(1,1,1)}}
    checks,fixed = compile_checks({1,2,3,4},groups,[(-3,-3),(4,4)])
    assert fixed=={3:0,4:1} and set(checks)=={(4,0),(8,1),(3,1)}
    for unexpected in (groups,{(1,2,3):{x for x in cube if sum(x)%2}}):
        try:
            compile_checks({1,2,3,4},unexpected,[(1,4)])
        except ValueError as err:
            assert "nonaffine" in str(err)
        else:
            raise AssertionError("unpaid nonaffine relation")
    n,rows = affine(5,[((1,2,3),1),((3,4,5),0)])
    bad = rows+((1,4),)
    try:
        JointExtension(SimpleNamespace(n=n,clauses=bad))
    except ValueError as exc:
        assert "no verified intersection" in str(exc)
    else:
        raise AssertionError("mixed formula should be declined")
    # Yet this signed formula has a full completion.
    joint = Joint(rows)
    word = joint.ordered({1:1})
    assert all(any(word[abs(x)]==(x>0) for x in c) for c in bad)
    print("forced regroup, global mixed refusal with an actual witness",checks,flush=True)


def current():
    n,rows = one()
    d = Joint(rows)
    # Every individual three-end table misses one different joint assignment.
    for b in d.blocks:
        T = b.feasible({})
        assert len(T)==7
        assert all(len({(x[i],x[j]) for x in T})==4 for i,j in combinations(range(3),2))
    assert len(d.groups)==1 and len(d.groups[1,2,3])==4
    assert d.rows[-1]==(7,1)
    print("five separate projections, four points, learned equation",d.rows[-1],flush=True)

    # Opposite parities alone already meet the earlier list test at small size.
    for eqs in ([((1,2,3),1),((1,2,3),0)],[((1,2,3),1),((1,2,3),1)]):
        n,rows = affine(3,eqs)
        rec = forward(n,rows,False)
        old = OrderedPair(rec)
        w = old.other.extension()
        assert bool(w)==bool(eqs[1][1])
        print("previous entry passes, labels, compatible",len(rec.triples),bool(w),flush=True)
    n,rows = affine(5,[((1,2,3),1),((3,4,5),1)])
    rec = forward(n,rows,False)
    d = JointPair(rec)
    assert isinstance(d.other,JointExtension)
    assert isinstance(d.other.parts[0][1],Joint)
    assert next(d.other.inputs()) is not None
    print("two distinct linked triples",len(rec.triples),branch_measure(rec),flush=True)


if __name__=="__main__":
    all_relations()
    no_mixture()
    current()
