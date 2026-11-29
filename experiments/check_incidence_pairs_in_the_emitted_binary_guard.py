"""Price the emitted guard's hidden incidence at the original positive temperature."""

from fractions import Fraction
from itertools import product
from random import Random

from balanced_cuts_of_the_native_matching_guard import square_order
from binary_guard_marginal_on_reordered_matching_covers import GuardFiber,pin_table
from check_sampling_the_full_weighted_guard_cover import literal_clause,literal_trace
from incidence_pairs_in_the_emitted_binary_guard import EmittedIncidences,focal_ring_table,lane_mass,read_signs
from sampling_the_full_weighted_guard_cover import Elimination,NativeGuard,factor_graph,recover_cells


BETA = 256
D = Fraction(1,1<<BETA)


def shape(z):
    return tuple(v/z[0] for v in z)


def literal_sign_controls():
    cases = reads = direct_errors = 0
    for signs in product(range(2),repeat=3):
        row = tuple((1-2*s)*(i+1) for i,s in enumerate(signs))
        graph = EmittedIncidences((row,),3)
        native = NativeGuard((row,),3,BETA)
        hist = {h:literal_trace((row,),3,BETA,guard_word=h)[0] for h in range(16)}
        assert read_signs(((1,2,3),),3,hist)==(tuple(1-2*s for s in signs),)
        reads += 3
        for i in range(3):
            item = graph.focal(0,i)
            table = focal_ring_table(4,item,0)
            ground = sum(item.ground,())
            body = []
            raw = []
            for a,c in product(range(2),repeat=2):
                h = (a<<item.pair[0])|(c<<item.pair[1])
                value = hist[h]
                raw.append(value)
                body.append(Fraction(value,table[a][c]))
                fiber = GuardFiber(native,h)
                sampler = fiber.sampler(order=tuple(sorted(fiber.graph)),digits=None)
                assert sampler.contract(None).integer_lower==value
                cases += 1
            assert all(abs(v-g)<Fraction(1,1<<175) for v,g in zip(shape(body),ground,strict=True))
            raw_det = raw[0]*raw[3]-raw[1]*raw[2]
            direct_errors += int(((raw_det>0)-(raw_det<0))!=1-2*signs[i])
    assert direct_errors>0
    return cases,reads,direct_errors


def conditional_exteriors():
    rows = ((1,-2,3),(-1,4,5),(2,-4,6),(-3,-5,-6))
    n = 6
    graph = EmittedIncidences(rows,n)
    native = NativeGuard(rows,n,BETA)
    item = graph.focal(0,1)
    keep = {v-1 for lit in rows[0] for v in native.parent.copies[abs(lit)]}
    rng = Random(9257)
    total = 0
    for _ in range(8):
        outside = graph.exterior(item,rng.randrange(1<<graph.length))
        frozen = rng.getrandbits(native.parent.width)
        table = focal_ring_table(graph.length,item,outside)
        corrected = []
        for a,c in product(range(2),repeat=2):
            h = outside|(a<<item.pair[0])|(c<<item.pair[1])
            f = GuardFiber(native,h)
            fixed = set(f.graph)-keep
            tables = [pin_table(tab,fixed,frozen) for tab in f.tables]
            remain = factor_graph(tab.sites for tab in tables)
            assert set(remain)==keep
            z = Elimination(tables,tuple(sorted(remain))).integer_lower
            corrected.append(Fraction(z,table[a][c]))
            total += 1
        assert all(abs(v-g)<Fraction(1,1<<150) for v,g in zip(shape(corrected),sum(item.ground,()),strict=True))
    return total


def local_prices():
    local = 0
    for signs in product(range(2),repeat=3):
        for bits in product(range(2),repeat=3):
            truth = sum(s^b for s,b in zip(signs,bits,strict=True))
            for guard in (0,1):
                measured = Fraction(literal_clause(signs,(guard,*bits),BETA),1<<(BETA*28))
                ground = truth if guard else 1
                assert ground<=measured<=ground+2**29*D
                local += 1
    for degree in (1,2,3,4,9,16,17,24,35):
        z = lane_mass(degree)
        assert 2<=z<=2+80*Fraction(1,1<<128)
    for degree in range(1,1000):
        w = max(1,degree//2)
        assert (degree+1)**2*(1<<256)<=16*(1<<(BETA*w))
    assert ((2+80*Fraction(1,1<<128))**3-8+8*D)*2**34<Fraction(1,1<<81)
    assert 2**8*3**13<2**29 and 2**8*3**16<2**34
    return local


def physical_emitted_pairs():
    rows,n = square_order(2)
    graph = EmittedIncidences(rows,n)
    cells = recover_cells(rows,n)
    native = NativeGuard(rows,n,BETA)
    order = None
    controls = []
    for j in (2,58):
        item = graph.focal(j,0)
        outside = graph.exterior(item,(1<<graph.length)-1,balanced=True)
        table = focal_ring_table(graph.length,item,outside)
        ground = [table[a][c]*item.ground[a][c] for a,c in product(range(2),repeat=2)]
        expected = [Fraction(x,sum(ground)) for x in ground]
        bounds = []
        for a,c in product(range(2),repeat=2):
            h = outside|(a<<item.pair[0])|(c<<item.pair[1])
            fib = GuardFiber(native,h)
            sampler = fib.sampler(cells,digits=22,order=order)
            order = sampler.order
            bounds.append(sampler.contract(22).integer_bounds())
            del fib,sampler
        lower = sum(x for x,_ in bounds)
        upper = sum(x for _,x in bounds)
        error = max(max(abs(Fraction(lo,upper)-p),abs(Fraction(hi,lower)-p))
                    for (lo,hi),p in zip(bounds,expected,strict=True))
        assert error<Fraction(1,1<<55)
        a,b,c,d = bounds
        if item.literal>0:
            assert a[0]*d[0]>b[1]*c[1]
        else:
            assert a[1]*d[1]<b[0]*c[0]
        controls.append((item.pair,item.literal,len(item.zero_guards),tuple(round(float(p),6) for p in expected)))
    return controls


def packings():
    total = cuts = 0
    rng = Random(1887)
    for q in (2,3,4,8):
        rows,n = square_order(q)
        graph = EmittedIncidences(rows,n)
        cells = recover_cells(rows,n)
        owners = cells.variables+cells.clauses
        groups = [set() for _ in range(q*q)]
        for v,u in enumerate(owners):
            groups[u].add(v)
        for group in groups:
            assert len(group)==38
            seen = {min(group)}
            todo = list(seen)
            while todo:
                v = todo.pop()
                adj = ({n+j for j in graph.occurrences[v]} if v<n else {abs(x)-1 for x in rows[v-n]})
                for x in adj&group-seen:
                    seen.add(x)
                    todo.append(x)
            assert seen==group
        examples = [set(range(n)),{i for i,u in enumerate(owners) if u<q*q//2}]
        examples += [set(rng.sample(range(graph.length),graph.length//2)) for _ in range(5)]
        for left in examples:
            incident = sum((v-1 in left)!=(n+j in left) for j,row in enumerate(rows) for v in map(abs,row))
            mixed = sum(bool(g&left) and bool(g-left) for g in groups)
            assert incident>=mixed
            chosen = graph.pack(left)
            assert incident-6<=3*5*graph.degree*(3*graph.degree+7)*len(chosen)
            used = set()
            for item in chosen:
                assert (item.pair[0] in left)!=(item.pair[1] in left)
                assert not used&item.footprint and not item.zero_guards&set(item.pair)
                used.update(item.footprint)
            assert len(chosen)>0 or incident==0
            total += len(chosen)
            cuts += 1
    return cuts,total


if __name__=='__main__':
    print("all signed clamped masses, decoded literal signs, errors without removing a direct wire",
          literal_sign_controls(),flush=True)
    print("body sums with arbitrary exterior raw lanes and guard bits",conditional_exteriors(),flush=True)
    print("actual private clause multiplicities, both active and inactive",local_prices(),flush=True)
    print("literal-order pairs on the 128-clause positive square",physical_emitted_pairs(),flush=True)
    print("physical guard cuts and disjoint incidence pairs",packings(),flush=True)
