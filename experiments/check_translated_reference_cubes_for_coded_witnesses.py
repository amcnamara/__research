"""Check the compiled SAT, literal indices, erased-panel decoder and flag bounds."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, lcm
from random import Random

import networkx as nx

from tempering_the_balanced_reference_index import literal_true
from translated_reference_cubes_for_coded_witnesses import (
    CodedSource, ReferenceFlag, evaluation_field, quotient, rs_candidate)


def holds(rows, word):
    return all(any(literal_true(v,word) for v in row) for row in rows)


def fixed_source(t, word):
    return [(i+1 if (word>>i)&1 else -(i+1),) for i in range(t)]


def literal_lifts():
    count = distances = named = 0
    for t,rows in ((1,[]),(3,[()]),(3,[(1,-2,3),(-1,2)]),(4,[(1,),(-2,3),(4,-3)])):
        code = CodedSource(t,rows)
        assert 16*code.panel_size*code.repetitions >= 15*code.full_size
        assert code.full_size >= 4096*(t+1) and 512*code.distance>=225*code.full_size
        words = []
        for message in range(1 << t):
            u = code.extension(message)
            assert (u & ((1 << t)-1)) == message and holds(code.rows,u) == code.satisfies(message)
            words.append(u)
            count += 1
        for u,v in combinations(words,2):
            assert (u^v).bit_count() >= code.distance
            distances += 1
    code = CodedSource(3,fixed_source(3,5))
    other = CodedSource(3,fixed_source(3,2))
    assert len(code.rows)==len(other.rows) and code.rows[3:]==other.rows[3:]
    free = (1 << 0) | (1 << (code.size-1))
    center = code.extension(5) ^ (1<<8)
    declared,rows,switch = code.comparator(center,free)
    assert declared==code.full_size and switch==code.size+1
    draw = code.unique_reference_witness(5,center,free)
    class Rank:
        def __init__(self, rank):
            self.rank = rank
        def randrange(self, cap):
            assert cap==5
            return self.rank
    valid = [draw(Rank(r)) for r in range(5)]
    assert len(set(valid))==5
    for i,v in enumerate(valid):
        assert holds(rows,v) and ((v>>code.size)&1)==int(i==4)
        raw = v & ((1<<code.size)-1)
        if i==4:
            assert raw==code.extension(5)
        else:
            assert (raw^center)&~free==0
        if code.full_size>code.size+1:
            assert not holds(rows,v^(1<<(code.size+1)))
        named += 1
    return count,distances,named,len(code.rows),len(rows),code.full_size


def field_tests():
    rng = Random(1317)
    count = 0
    for bits in (3,4,5):
        field = evaluation_field(bits)
        for dim in range(1,5):
            for retained in range(dim,field.q+1,2):
                for _ in range(6):
                    f = tuple(rng.randrange(field.q) for _ in range(dim))
                    xs = rng.sample(range(field.q),retained)
                    values = [field.evaluate(f,x) for x in xs]
                    e = (retained-dim)//2
                    for j in rng.sample(range(retained),e):
                        values[j] ^= rng.randrange(1,field.q)
                    assert rs_candidate(list(zip(xs,values)),dim,field)==f
                    count += 1
    assert quotient([1,0,1],[1,1],evaluation_field(4)) == [1,1]
    return count


def add_row_noise(code, received, row, flips, delta):
    count = 0
    for rep in range(code.repetitions):
        for v in range(code.q):
            if (v&delta).bit_count()%2:
                received ^= 1 << (code.core+rep*code.panel_size+row*code.q+v)
                count += 1
                if count==flips:
                    return received
    raise AssertionError("requested too many flips of a symbol difference")


def decoding():
    rng = Random(60844)
    code = CodedSource(8,[(1,-2,3)])
    attempts = 0
    for _ in range(24):
        w = rng.randrange(256)
        if not code.satisfies(w):
            w |= 1
        enc = code.extension(w)
        erased_count = rng.randrange(code.full_size//7)
        changed_count = (code.full_size//4-erased_count)//2
        edits = rng.sample(range(code.size),changed_count+erased_count)
        changed = sum(1 << v for v in edits[:changed_count])
        erased = sum(1 << v for v in edits[changed_count:])
        assert code.decode_cube(enc^changed,erased)==w
        attempts += 1
    w = 245
    assert code.satisfies(w)
    received = code.extension(w)
    for z in range(code.q//2):
        received = add_row_noise(code,received,z,code.q*code.repetitions//4+1,1)
    cost = (received^code.extension(w)).bit_count()
    assert cost<=code.full_size//8 and code.dimension==2
    hard = code.hard_decisions(received,0)
    assert rs_candidate([(z,a) for z,a,_ in hard],code.dimension,code.field) is None
    assert code.decode_cube(received,0)==w
    return attempts,cost,code.full_size//8,len(set(c for _,_,c in hard))


def exact_cubes():
    rng = Random(537)
    cases = 0
    for n in range(1,9):
        for _ in range(20):
            w = rng.randrange(1<<n)
            v = rng.randrange(1<<n)
            center = rng.randrange(1<<n)
            order = rng.sample(range(n),n)
            flag = ReferenceFlag(center,tuple(order))
            mu_w,mu_v = [],[]
            for j in range(n+1):
                c,free = flag.cube(j)
                xs = [x for x in range(1<<n) if not (x^c)&~free]
                dist = Counter((x^w).bit_count() for x in xs)
                fixed = ((w^c)&~free).bit_count()
                assert set(dist)==set(range(fixed,fixed+j+1))
                assert all(v==comb(j,h-fixed) for h,v in dist.items())
                mu_w.append(F(sum(h*m for h,m in dist.items()),len(xs)))
                mu_v.append(F(2*((v^c)&~free).bit_count()+j,2))
                cases += 1
            for i,j in product(range(n+1),repeat=2):
                assert (w^v).bit_count() <= mu_w[i]+mu_v[j]+F(abs(i-j),2)
                assert (w^v).bit_count() <= 3*max(mu_w[i],mu_v[j])
    for r in range(1,25):
        n = 3*r
        flag = ReferenceFlag((1<<r)-1,tuple(range(r,n))+tuple(range(r)))
        w,v = 0,(1<<n)-1
        c,free = flag.cube(2*r)
        assert flag.center.bit_count()==r and not (c^v)&~free and free.bit_count()==2*r
    return cases,24


def planted_flags():
    # All equal-size unsigned layouts share the literal code. Test one canonical
    # erased cube per flag, including a witness appearing only at a late level.
    rng = Random(474)
    code = CodedSource(4,[])
    order = tuple(rng.sample(range(code.size),code.size))
    r = code.full_size//8
    fast = ReferenceFlag(0,order)
    _,free = fast.cube(2*r)
    found = set()
    for w in range(16):
        enc = code.extension(w)
        flag = ReferenceFlag(enc^free,order)
        assert (flag.center^enc).bit_count() > r
        assert code.witness_from_flag(flag)==w
        found.add(w)
    assert len(found)==16
    return len(found),2*r,9*code.full_size//64


def stationary_crossings():
    """Maximize flow with independent per-cube normalizers, split maxima and leakage."""
    rng = Random(829)
    tests = atoms = 0
    for n in range(2,6):
        words = tuple(range(1<<n))
        for witnesses in ((), (0,), (words[-1],), (1,words[-2])):
            flags = [ReferenceFlag(rng.choice(words),tuple(rng.sample(range(n),n)))
                     for _ in range(3)]
            caps = [[F(0) for _ in words] for _ in (0,1)]
            sources = []
            leak = F(0)
            for j in range(n+1):
                choices = [1+rng.randrange(7) for _ in flags]
                for flag,choice in zip(flags,choices):
                    weight = F(choice,(n+1)*sum(choices))
                    c,free = flag.cube(j)
                    cube = {x for x in words if not (x^c)&~free}
                    assert len(cube)==1<<j
                    good = {(0,x,h):500+rng.randrange(150) for x in cube for h in (1,2)}
                    good.update({(1,x,h):500+rng.randrange(150) for x in witnesses for h in (1,2)})
                    bad = {(b,x,0):1+rng.randrange(3) for b in (0,1) for x in words}
                    total = sum(good.values())+sum(bad.values())
                    leak += weight*F(sum(bad.values()),total)
                    for (b,x,h),a in (good|bad).items():
                        caps[b][x] += weight*F(a,total)
                        atoms += 1
                    sources.append((weight,cube))
            assert sum(map(sum,caps))==1
            scale = lcm(*(m.denominator for row in caps for m in row))
            for r in range(n+1):
                graph = nx.DiGraph()
                for x in words:
                    graph.add_edge('s',(0,x),capacity=int(scale*caps[0][x]))
                    graph.add_edge((1,x),'t',capacity=int(scale*caps[1][x]))
                    for y in words:
                        if (x^y).bit_count()<=r:
                            graph.add_edge((0,x),(1,y),capacity=scale)
                flux = F(nx.maximum_flow_value(graph,'s','t'),scale)
                upper = sum(weight*F(sum(any((x^w).bit_count()<=r for w in witnesses)
                                             for x in cube),len(witnesses)+len(cube))
                            for weight,cube in sources)
                assert flux <= 2*leak+F(13,10)*upper
                tests += 1
    return tests,atoms


def many_witness_transport():
    """Couple exact normalized report mass across two disjoint index ranges."""
    code = CodedSource(3,[])
    radius = code.full_size//8
    messages = [code.extension(i) for i in range(8)]
    checks = reference_words = 0
    for count in range(1,9):
        k = count.bit_length()-1
        for lib in range(1,count+1):
            zero = [F(0) for _ in range(lib)]
            one = [F(0) for _ in range(lib)]
            for i,center in enumerate(messages[:lib]):
                for j in range(2*k+2):
                    ref = [(center^x,1000+(11*x+23*i+j)%173) for x in range(1<<j)]
                    active = [1000+(3*w+17*i+j)%173 for w in range(count)]
                    total = sum(a for _,a in ref)+sum(active)+1
                    if j<=k:
                        for w,a in enumerate(active[:lib]):
                            one[w] += F(a,lib*total)
                    else:
                        for x,a in ref:
                            assert (x^center).bit_count()<=radius
                            assert all((x^y).bit_count()>radius for y in messages[:count] if y!=center)
                            zero[i] += F(a,lib*total)
                            reference_words += 1
            # In units of index mass 1/(N+1), source and destination
            # parts for each message provide a feasible reversible coupling.
            flux = sum(min(a,b) for a,b in zip(zero,one))
            assert F((k+1)*lib,4*count)<=flux<=F(2*(k+3)*lib,count)
            checks += 1
    return checks,reference_words


def isolation():
    count = maps = 0
    for t in (1,2,3):
        for size in range(1,(1<<t)+1):
            witnesses = range(size)
            m = (size-1).bit_length()+1
            success = trials = 0
            for linear in product(range(1<<t),repeat=m):
                sizes = Counter(sum(((w&row).bit_count()%2)<<j for j,row in enumerate(linear))
                                for w in witnesses)
                success += sum(v==1 for v in sizes.values())
                trials += 1<<m
            assert F(success,trials)>=F(3,16)
            count += 1
            maps += trials
    return count,maps


if __name__=="__main__":
    print("literal messages, distances, lifted comparator words, rows and total raw names",
          *literal_lifts(),flush=True)
    print("Reed-Solomon errors and erasures",field_tests(),flush=True)
    print("soft cube decodes, adversarial flips, cap and reliabilities",*decoding(),flush=True)
    print("complete small cubes and attaining three-radius flags",*exact_cubes(),flush=True)
    print("planted messages recovered, later level and single erased level",*planted_flags(),flush=True)
    print("normalized projected maximum flows and weighted physical test atoms",
          *stationary_crossings(),flush=True)
    print("multi-witness capacities and verified high-level references",*many_witness_transport(),flush=True)
    print("isolated-set controls and affine hashes",*isolation(),flush=True)
