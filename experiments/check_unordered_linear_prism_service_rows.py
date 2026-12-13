"""Unordered checks on received comparison rows. Pass bare or decorated to redo the literal input."""
from collections import Counter
from random import Random
from sys import argv
from types import SimpleNamespace

from check_disjoint_name_measurements_on_the_original_sat_prism import original_bits
from check_numbered_transposition_of_two_three_use_prism_contacts import make, read
from check_physical_linear_successors_on_prism_measurements import rewire
from check_recovered_successor_lengths_on_linear_prism_ports import model
from check_three_positive_uses_at_two_unobserved_sat_names import folded, literal_loss
from linear_positive_triples_on_a_programmable_prism import LinearMarker, Program
from perfect_matchings_in_received_exact_one_prism_ports import exact_permanent
from seeded_exact_one_ports import solutions
from unordered_linear_prism_service_rows import UnorderedLinearReference, UnorderedShore, contract


def projected(p,rng):
    job = p.prism()
    n = len(job.prism)
    law = SimpleNamespace(n=n,ends=list(job.prism.edges()))
    old = p.ground(p.default)&((1<<n)-1)
    items = [(j,(1<<u)^(1<<v),b) for j,(u,v,b) in enumerate(job.checks)]
    rng.shuffle(items)
    return UnorderedShore(law,old,items)


def verify(rows,reader,taps,no,rng,pins=None,weight=None):
    data = list(rows)
    rng.shuffle(data)
    ref = UnorderedLinearReference(reader,pins or {},data,weight=weight)
    shore, = ref.shores
    assert len(ref.empty_reasons)==1
    assert Counter(Counter(x for row in shore.clauses for x in row).values())==(
        Counter({2:1,4:1}) if no else Counter({2:3}))
    assert (shore.component is None)==bool(no)
    assert shore.unit==191102976
    assert ref.fiber.lift_count==1<<19880
    hist = Counter()
    def check(w):
        bits = original_bits(reader,w)
        assert all(bits[u]^bits[v]==b for (u,v),b in data)
        return bits[taps[0]]^bits[taps[1]]
    for selected in solutions(shore.clauses):
        w = ref.fiber.lift(shore.lift(selected,rng),rng)
        hist[check(w)] += 1
    assert hist==Counter({0:1,1:0 if no else 2})
    print("complete unordered lift",no,hist)
    if not no:
        assert shore.mass(exact_permanent)==573308928
        w = ref.draw(rng)
        b = check(w)
        if pins is not None:
            lost,full = reader.native.complete(w)
            assert all(full[u]==v for u,v in pins.items())
            assert all(full[u]^full[v]==d for (u,v),d in data)
            assert full[taps[0]]^full[taps[1]]==b
            assert literal_loss(reader.native.printed,full,set(full))==lost
            print("literal unordered sample",b,lost)


def tests():
    rng = Random(2401)
    for no in (0,1):
        for triads in (False,True):
            p = LinearMarker(folded(no),folded=True,triads=triads).program
            shore = projected(p,rng)
            job = p.prism()
            z,offset = job.probe
            hist = Counter()
            for selected in solutions(shore.clauses):
                w = shore.lift(selected,rng)
                assert all(((w>>u)^(w>>v))&1==b for u,v,b in job.checks)
                hist[(w>>z)&1^offset] += 1
            assert hist==Counter({0:1,1:0 if no else 2})
            assert shore.unit==job.ground_factor
            print("unordered logical links",no,p.m,hist)
            if not triads:
                _,reader,data,tap = model(p,31)
                verify(data,reader,tap,no,rng)
    for size in (2,4,6):
        p = [None]*(6*size)
        for i in range(size):
            for j in range(3):
                a = 3*i+j
                b = 3*(size+(i+(j==2))%size)+j
                p[a],p[b] = b,a
        program = Program(tuple(p))
        s = projected(program,rng)
        assert s.mass(exact_permanent)==s.unit*(2**size+1)
        w = s.draw(exact_permanent,rng)
        assert all(((w>>u)^(w>>v))&1==b for u,v,b in program.prism().checks)
    # Erase both the numeric labels and the order of the sources and the service triples.
    for m in range(2,34):
        for _ in range(16):
            perm = [None]*(3*m)
            for j in range(3):
                s = rng.randrange(1,m)
                for i in range(m):
                    perm[3*i+j] = 3*((i+s)%m)+j
            p = Program(tuple(perm))
            names = list(range(1,9*m+1))
            rng.shuffle(names)
            rows = [tuple(rng.sample([names[u-1] for u in row],3)) for row in p.circuit().clauses]
            rng.shuffle(rows)
            clauses,groups,tags = contract(rows)
            assert len(clauses)==m and len(tags)==6*m
            assert {frozenset(names[3*i] for i in cyc) for cyc in p.cycles()}=={
                frozenset(u for u in groups if groups[u]==v) for v in set(groups.values())}
    print("512 fully scrambled service tables passed")


if __name__=="__main__":
    if len(argv)==1:
        tests()
    else:
        assert len(argv)==2 and argv[1] in ("bare","decorated")
        printed,pins,before,after,tap,_ = make(argv[1]=="decorated")
        reader,reference,_ = read(printed,pins)
        for no,old in enumerate((before,after)):
            verify(rewire(old,no),reader,tap,no,Random(2401),pins,reference.spins.q)
