"""Check the local linearization, guarded assignments, signed defaults and true counts."""
from collections import Counter
from itertools import permutations, product
from random import Random
from types import SimpleNamespace

from check_a_single_service_exchange_in_the_three_partition_sat_prism import (
    physical_default, physical_frame, successor_instance)
from check_three_positive_uses_at_two_unobserved_sat_names import folded
from check_numbered_transposition_of_two_three_use_prism_contacts import count, triangle_rich_cubic
from linear_positive_triples_on_a_programmable_prism import (
    LinearMarker, Program, Split, linear, linear_marker)
from seeded_exact_one_ports import solutions
from three_positive_uses_for_a_guarded_prism_marker import literal, three_use_marker, valid
from two_unmeasured_sat_names_in_a_parsimonious_prism import ThreeFillShore


def section_five():
    # Rebuild the two squares and six relations of Döcker et al. §5 up to index choices.
    x = (1,2,3)
    z,d,e,y = ((j,j+1,j+2) for j in (4,7,10,13))
    f,b,a,c = 16,17,18,19
    parts = []
    for i in range(3):
        j,k = (i+1)%3,(i-1)%3
        parts.append(((f,d[i],e[i]),(z[j],d[j],d[k]),(z[k],e[j],e[k]),
                      (y[i],b,z[i]),(a,x[j],y[k]),(c,x[k],y[j])))
        assert sorted(v for row in parts[-1] for v in row)==[v for v in range(1,20) if v!=x[i]]
    gates = sum(parts,())
    assert linear(gates)
    terms = tuple(solutions(gates))
    assert Counter(tuple(int(u in w) for u in x) for w in terms)=={(0,0,0):1,(1,1,1):1}
    print("linear equality boundary counts",terms)


def local():
    # Enumerate all twelve bits including successors, with no equality assumed.
    hits = Counter()
    for word in product((0,1),repeat=12):
        x,u,v,y = [word[j:j+3] for j in range(0,12,3)]
        if any(sum(row)!=1 for row in (x,u,v,*zip(x,u,v))):
            continue
        if all(y[j]+v[(j+1)%3]+u[(j-1)%3]==1 for j in range(3)):
            assert x==y
            assert all(u[(j+1)%3]==v[(j-1)%3]==x[j] for j in range(3))
            hits[x,y] += 1
    assert len(hits)==3 and set(hits.values())=={1}
    print("all 4096 boundary words",hits)
    # One forbidden same-row occurrence can create a double overlap.
    try:
        Program((3,2,1,0,5,4))
    except ValueError as error:
        assert "same-row" in str(error)
    else:
        raise AssertionError("accepted a same-row successor")


def census(model):
    g = model.program
    circuit = g.circuit()
    if g.m<=2:
        words = [w for w in range(1<<18) if valid(circuit,w)]
    else:
        words = [sum(1<<(x-1) for x in w) for w in solutions(circuit.clauses)]
    old = model.source.old
    true = {w for w in range(1<<old.variables) if valid(old,w)}
    assert len(words)==len(true)
    assert {model.decode(w) for w in words}==true
    assert {model.lift(w) for w in true}==set(words)
    return Counter(literal(w,g.marker)^g.inverted for w in words)


def endpoint(g):
    job = g.prism()
    spin = g.ground(g.default)
    law = SimpleNamespace(ends=list(job.prism.edges()),n=len(job.prism))
    shore = spin & ((1<<law.n)-1)
    rows = [(i,(1<<x)^(1<<y),t) for i,(x,y,t) in enumerate(job.checks)]
    if g.m>9:
        graph,_ = triangle_rich_cubic(job.prism)
        def energy(w):
            return -w.bit_count()+2*sum((w>>u)&(w>>v)&1 for u,v in graph.edges())
        law.spins = SimpleNamespace(n=law.n,floor=-8*law.n,energy=energy)
        tests = tuple(q[1:] for q in rows)
        assert not count(law,shore^((1<<law.n)-1),tests)[0]
        site,offset = job.probe
        return tuple(count(law,shore,tests+((1<<site,offset^b),))[0] for b in range(2))
    assert not ThreeFillShore(law,shore^((1<<law.n)-1),rows).count
    site,offset = job.probe
    return tuple(ThreeFillShore(law,shore,rows+[(len(rows),1<<site,offset^b)]).count
                 for b in range(2))


def compare(programs,expected,check_shores=True):
    g,k = programs
    assert g.m==k.m and g.marker==k.marker
    first,second = g.prism(),k.prism()
    assert first.probe==second.probe
    assert first.ground_factor==second.ground_factor==2**(9*g.m)*3**(3+first.spare)
    spin = g.ground(g.default)
    assert spin==k.ground(k.default)
    if check_shores:
        for a,n in zip(programs,expected,strict=True):
            assert endpoint(a)==(first.ground_factor,n*first.ground_factor)
    frame = physical_frame(first)
    d = physical_default(frame,spin)
    (p,t),(q,h) = first.physical(frame),second.physical(frame)
    assert t==h and d[t[0]]==d[t[1]]
    assert set(t).isdisjoint({v for row,b in p+q for v in row})
    assert all(d[x]^d[y]==z for (x,y),z in p+q)
    assert [(y,t) for (_,y),t in p]==[(y,t) for (_,y),t in q]
    assert sorted(x for (x,_),_ in p)==sorted(x for (x,_),_ in q)
    delta = [i for i,(u,v) in enumerate(zip(g.successor,k.successor,strict=True)) if u!=v]
    slots = [i for i,(u,v) in enumerate(zip(first.checks,second.checks,strict=True)) if u!=v]
    assert slots==[2+27*g.m+3*i for i in delta]
    assert sum(a!=b for a,b in zip(p,q,strict=True))==30*len(delta)
    print("signed default",g.m,len(d),t,"changed",slots,"unit",first.ground_factor)
    return len(slots)


def compact_and_large():
    for small in (True,False):
        sources = [folded(no) if small else three_use_marker(1,cnf,1) for no,cnf
                   in enumerate((((1,-1),),((1,),(-1,))))]
        for triads in (False,True):
            models = [LinearMarker(s,folded=small,triads=triads) for s in sources]
            programs = [a.program for a in models]
            expected = (2 if small else 4,0)
            for s,a,g,w in zip(sources,models,programs,expected,strict=True):
                if not triads:
                    old,spin = successor_instance(s,small)
                    assert spin==g.ground(g.default)
                    assert not linear(old.circuit.clauses)
                    assert old.probe==g.prism().probe
                else:
                    assert g.advances(3)
                if g.m<=18:
                    assert census(a)==Counter({0:1,1:w})
                else:
                    assert a.decode(a.lift(a.initial))==a.initial
            if not triads or small:
                assert compare(programs,expected)==((4 if small else 12)
                                                               if triads else (2 if small else 6))
            if small and not triads:
                assert programs[0].advances(2) and not programs[1].advances(2)
            print("compiler",small,triads,g.m,"cycle inventory",Counter(map(len,g.cycles())))
    rng = Random(344)
    for i in range(50):
        cnf = tuple(tuple(rng.choice((-2,-1,1,2)) for _ in range(3)) for _ in range(5))
        a = linear_marker(2,cnf,2,triads=bool(i%2),pad_to=160)
        assert a.program.m==(1440 if i%2 else 160)
        assert a.decode(a.program.default)==a.initial


def latin_square_pin_control():
    rainbow = [choice for choice in permutations(range(3))
               if len({(row + col) % 3 for row, col in enumerate(choice)}) == 3]
    assert len(rainbow) == 3
    for row, col in product(range(3), repeat=2):
        assert sum(choice[row] == col for choice in rainbow) == 1


def four_moves():
    # First sample at side four using random seed 7. One transposition in the last class.
    a = tuple(range(12))
    b = (0,1,2,3,10,11,6,8,4,7,5,9)
    c = (0,1,2,3,7,6,11,5,10,4,8,9)
    d = (*c[:8],c[11],c[9],c[10],c[8])
    programs = []
    for no,last in enumerate((c,d)):
        rows = tuple(tuple(x+1 for x in col[i::4]) for col in (a,b,last) for i in range(4))
        # Move the row containing the tap to the front. Its marked slot is second.
        rows = tuple(tuple(sorted(row,key=lambda x:(x>4,x!=10))) if j==1 else row
                     for j,row in enumerate(rows))
        rows = (rows[1],rows[0],*rows[2:])
        p = Split(rows,by_color=True)
        assert p.program.marker==4 and p.rows[0][1]==10
        projected = tuple(solutions(p.rows[:8]))
        assert Counter(10 in word for word in projected) == {False: 6, True: 8}
        odd_at_every_color = {
            word for word in projected
            if all(sum(label in word for label in row) % 2 == 1 for row in p.rows[8:])
        }
        old = tuple(solutions(p.rows))
        assert odd_at_every_color == set(old)
        assert Counter(int(10 in w) for w in old)==Counter({0:1,1:2-2*no})
        g = p.program
        new = tuple(solutions(g.circuit().clauses))
        assert len(new)==len(old)
        programs.append(g)
    assert compare(programs,(2,0))==4


if __name__=="__main__":
    section_five()
    local()
    compact_and_large()
    latin_square_pin_control()
    four_moves()
