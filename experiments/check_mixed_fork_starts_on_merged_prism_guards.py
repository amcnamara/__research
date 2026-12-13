"""Replay the 141-site slot edits and a growing guard with unique mixed choices."""

from collections import Counter
from itertools import product
from types import SimpleNamespace

from branching_on_components_of_a_received_signed_prism_guard import components
from check_a_merged_prism_marker_with_pinned_pool_choices import (
    OneSix,branch_slot,data,stopping,switched,transpose)
from numbered_comparison_runs_at_the_coupled_coloring_guard import compile_program
from quadratic_horn_weights_on_signed_pivot_clauses import pair_orientation
from reading_a_single_viable_pair_in_an_unpadded_six_use_prism_guard import ShortCore
from recovering_mixed_fork_starts_from_a_merged_prism_guard import (
    MixedMarker,RestrictedCells,SignedGuard,SignedPaths,find,project,representative,satisfied)
from tripartite_prism_groups_on_a_cubic_torus import signs


def edits():
    restored = 0
    for ok,inv in product((True,False),repeat=2):
        g = switched(1,[(1,),(1 if ok else -1,)])
        program = compile_program(g.N,g.clauses,inv)
        source = data(SimpleNamespace(program=program))
        guard = SignedGuard(source,allow_rail_first=True)
        zero = next(guard.edges[3*i,3*i+row.index(guard.zero)]
                    for i,row in enumerate(guard.rows) if guard.zero in row)
        for site,value in ((74,1),(83,1),(83,0)):
            # A zero query compares the primary itself against the fixed zero.
            pair = (source.marker if value else zero,branch_slot(guard,site,inv if value else False))
            edited = transpose(program,*pair)
            rec = SimpleNamespace(edit=OneSix(edited))
            marker = MixedMarker(rec)
            assert marker.patterns==({site:value},)
            rule = marker.rule
            first,stats = find(rule)
            assert (first is None)==(marker.first is None)
            groups = [(tuple(core[v] for v in rule.search.pins),rule.mass(i,core))
                      for i,core in rule.groups()]
            mass = sum(q for _,q in groups)
            prior = rule.acquire()
            if site==74:
                assert prior is None
                assert mass==(717120 if ok else 0)
                assert all(t==(1,0) for t,_ in groups)
            elif value:
                assert mass==(145152 if ok else 62208)
            else:
                assert mass==(1465920 if ok else 93312)
            if marker.first is not None:
                word = representative(rule,marker.first)
                assert word[site-1]==value
                assert satisfied(g.clauses,dict(enumerate(word,1)))
                sel = marker.nonconstant()
                assert len(sel)==program.m//3 and ((source.marker in sel)^inv)
                assert rec.edit.accepts(sel)
                restored += 1
            assert rule.constants==1
            stopping(marker,1+mass)
            print("sign, inversion, tested primary, value, labels, prior, weights, credit",
                  ok,inv,site,value,rec.edit.pair,bool(prior),groups,marker.credit,flush=True)
    assert restored==10


def torus(s,blocked):
    """Generator only. Add one long parity with a prescribed right hand side."""
    assert s>=4 and not s&(s-1)
    def x(i,j):
        return 1+(i%s)*s+j%s
    cells = [(x(i,j),x(i+1,j),x(i,j+1)) for i,j in product(range(s),repeat=2)]
    rows = [c for j,t in enumerate(cells) for c in signs(t,sum(divmod(j,s))%2)]
    rows.extend(signs((x(0,0),x(s//2,0),x(0,s//2)),int(blocked)))
    g = switched(s*s,rows)
    y = g.positions[g.routes.branches[s*s][1]]+1
    return g,y


def trial(rows,site):
    p = SignedPaths(rows)
    rule = RestrictedCells(p,({site:1},))
    assert len(rule.cells)==1 and rule.constants==1
    try:
        ShortCore(p)
    except ValueError as exc:
        assert "large surviving route component" in str(exc)
    else:
        raise AssertionError("cheap path table works")
    assert rule.acquire() is None
    first,(stats,) = find(rule)
    initial = stats["initial"]
    parts = components(tuple(initial))
    width = max(len({abs(t) for c in part for t in c}) for part in parts)
    q = len(pair_orientation(tuple(initial))[1])
    starts = Counter((len(c),sum(t>0 for t in c)) for c in stats["starts"])
    print("signed names, fork starts, residual, component, q-Horn deletions, local tests",
          len(p.names),len(rule.search.pins),len(initial),width,q,starts,flush=True)
    assert (len(p.names),len(rule.search.pins),len(initial),width,q)==(11439,85,628,576,68)
    assert starts=={(2,0):84,(2,2):68,(3,3):68}
    assert stats["scopes"]==17
    assert Counter(tuple(sorted(map(abs,c))) for c in stats["projected"]).most_common()[-1][1]==4
    assert len(stats["projected"])==68
    if first is None:
        return None
    mass = rule.mass(*first)
    extra = representative(rule,first)
    assert extra[site-1]==1 and satisfied(rows,dict(enumerate(extra,1)))
    assert sum(first[1][v] for v in rule.search.pins[:16])==8
    assert mass.bit_length()==1307
    print("full core price",mass,flush=True)
    return extra


def growing():
    for blocked in (False,True):
        g,y = torus(4,blocked)
        # The solver sees only the signed primary clauses and the recovered unit.
        answer = trial(g.clauses,y)
        assert (answer is None)==blocked
        if not blocked:
            values = g.decode(answer)
            assert tuple(values[:16])==tuple((i+j)%2 for i,j in product(range(4),repeat=2))
            assert not values[16]


def pin_audit():
    """Check all two-name pin patterns on each of the two small cores."""
    from itertools import combinations
    from recovering_mixed_fork_starts_from_a_merged_prism_guard import Outside
    total = {False:0,True:0,None:0}
    for ok in (True,False):
        g = switched(1,[(1,),(1 if ok else -1,)])
        p = SignedPaths(g.clauses)
        base = RestrictedCells(p,({},))
        all_cores = [core for _,core in base.groups()]
        for names in combinations(sorted(p.core),2):
            for bits in product(range(2),repeat=2):
                pin = dict(zip(names,bits))
                expect = any(all(core[x]==b for x,b in pin.items()) for core in all_cores)
                rows = base.cells[0][0]+[(x if pin[x] else -x,) for x in names]
                try:
                    found = project(rows,p,{})
                except Outside:
                    total[None] += 1
                    continue
                assert (found is not None)==expect
                assert found is None or found in all_cores
                total[expect] += 1
    assert total=={False:1260,True:588,None:0}
    print("two-pin core checks",total,flush=True)


if __name__=="__main__":
    pin_audit()
    edits()
    growing()
