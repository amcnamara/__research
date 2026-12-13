"""Same frozen ordinary clauses, names and default as the prior non-linear contact test."""
from collections import Counter
from random import Random
from sys import argv

from check_a_single_service_exchange_in_the_three_partition_sat_prism import successor_instance
from check_disjoint_name_measurements_on_the_original_sat_prism import original_bits
from check_numbered_transposition_of_two_three_use_prism_contacts import (
    checked_repeated_words, complete, logical, make, matchings, measure, read)
from check_three_positive_uses_at_two_unobserved_sat_names import (
    check_general, folded, literal_loss, spins)
from linear_positive_triples_on_a_programmable_prism import LinearMarker, linear
from perfect_matchings_in_received_exact_one_prism_ports import exact_permanent
from reading_linear_prism_successors_from_ordered_comparisons import OrderedLinearReference
from repairing_measured_named_planar_sat_words import MeasuredNativeRepair
from signed_prism_ports_as_general_perfect_matchings import recovered_rows
from two_unmeasured_sat_names_in_a_parsimonious_prism import ComparedPrismReference


def rewire(old,no):
    source = folded(no)
    before,default = successor_instance(source,True)
    g = LinearMarker(source,folded=True).program
    assert default==g.ground(g.default)
    after = g.prism()
    assert before.probe==after.probe
    assert len(old)==30*len(before.checks)+14
    source_location = {x:i for i,(x,_,_) in enumerate(before.checks)}
    assert len(source_location)==len(before.checks)
    assert [(y,b) for _,y,b in before.checks]==[(y,b) for _,y,b in after.checks]
    out = []
    for i,(x,_,_) in enumerate(after.checks):
        j = source_location[x]
        for r in range(30):
            (u,_),_ = old[30*j+r]
            (_,v),t = old[30*i+r]
            out.append(((u,v),t))
    out.extend(old[-14:])
    assert sum(a!=b for a,b in zip(old,out,strict=True))==360
    return tuple(out)


def received(model):
    assert check_general(model)==[18]
    shore, = [s.old for s in model.minima.shores if s.count]
    tables,roots,extra = recovered_rows(model.law,shore,model.fiber.logical)
    assert not extra
    rows = [t.roots for t in tables if len(t.roots)>1]
    assert len(rows)==18 and linear(rows)
    assert Counter(r for row in rows for r in row)==Counter({r:3 for r in roots})
    # Recover the positive phase by taking the minority sign across the three possible words.
    signs = {}
    for t in tables:
        if len(t.roots)>1:
            assert len(t.words)==3 and all(len(v)==1 for v in t.words.values())
            mask = tuple(int(sum(a[i] for a in t.words)>=2) for i in range(3))
            for a in t.words:
                assert sum(x^y for x,y in zip(mask,a,strict=True))==1
            for r,b in zip(t.roots,mask,strict=True):
                assert signs.setdefault(r,b)==b
    assert set(signs)==roots
    return rows


def compare(decorated,registered):
    printed,pins,before,after,tap,default = make(decorated)
    first,second = rewire(before,0),rewire(after,1)
    assert tap==((1861788,1961922) if decorated else (1399436,1421410))
    assert all(default[x]^default[y]==b for (x,y),b in before+after+first+second)
    assert default[tap[0]]==default[tap[1]]
    reader,ref,bundles = read(printed,pins)
    matchings(bundles,pins,first,second,tap)
    assert ref.spins.energy(logical(bundles,default))==ref.spins.floor
    selected = {}
    for no,obs in enumerate((first,second)):
        projection,arms = measure(ref,bundles,obs,tap)
        assert (projection.received,len(projection.constraints),projection.dimension)==(2234,74,19880)
        g = 191102976
        assert {b:x[0] for b,x in arms.items()}==({0:g} if no else {0:g,1:2*g})
        for b,(mass,w,logical_word) in arms.items():
            assert logical(bundles,w)==logical_word and w[tap[0]]^w[tap[1]]==b
            assert all(w[x]^w[y]==t for (x,y),t in obs)
        model = ComparedPrismReference(reader,pins,obs,weight=ref.spins.q)
        assert model.g==g*(1 if no else 3)
        assert model.fiber.lift_count==1<<19880 and len(model.fiber.lanes)==2160
        assert model.floor==-320
        rows = received(model)
        acquired = OrderedLinearReference(reader,pins,obs,tap,weight=ref.spins.q)
        assert acquired.program==LinearMarker(folded(no),folded=True).program
        assert acquired.shore.unit==g
        assert acquired.shore.old in [s.old for s in model.minima.shores if s.count]
        if not no:
            assert acquired.shore.mass(exact_permanent)==model.g
        else:
            assert acquired.shore.component is None
        print("read",no,len(rows),"ground",model.g,"program",acquired.program,flush=True)
        rng = Random(51081)
        repair = MeasuredNativeRepair(reader,pins,obs)
        wanted = set(arms)
        for trial in range(1,41):
            named = (model if no else acquired).draw(rng)
            raw = original_bits(reader,named)
            b = raw[tap[0]]^raw[tap[1]]
            if b not in wanted:
                continue
            assert model.law.energy(spins(model,named))==model.floor
            bill = []
            for z in (named,repair.repair(named).word):
                lost,word = reader.native.complete(z)
                assert all(word[u]==b0 for u,b0 in pins.items())
                assert all(word[u]^word[v]==t for (u,v),t in obs)
                assert word[tap[0]]^word[tap[1]]==b
                assert literal_loss(reader.native.printed,word,set(word))==lost
                a,d,c = repair.prices.prices(z).actual
                assert a+d+c==lost
                bill.append((lost,1551*(a+d)+c))
                if b==1 and z==named:
                    selected[1]=word
            assert 16*bill[1][1]<45*4127940
            print("word",no,b,"trial",trial,"base and registered",bill,flush=True)
            wanted.remove(b)
            if not wanted:
                break
        assert not wanted
        del model,repair,word,acquired
    selected[0] = complete(reader,default,first+second,tap,0)
    if registered:
        out = checked_repeated_words(reader.native,reader.fibers.pinned,1551,[selected[0],selected[1]])
        print("registered",out,flush=True)
        assert out[0]==4127940 and out[2]==4127940*(750 if decorated else 570)


if __name__=="__main__":
    assert len(argv)>=2 and argv[1] in ("bare","decorated") and argv[2:] in ([],["registered"])
    compare(argv[1]=="decorated","registered" in argv)
