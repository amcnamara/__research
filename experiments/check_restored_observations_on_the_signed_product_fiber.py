"""Check a growing hidden staircase, cyclic residual, free seeds and a failing inverse."""
from itertools import combinations, product
from operator import xor
from functools import reduce
from random import Random
from check_centroid_factors_of_refactored_sat_joins import Print, legal, matrix
from check_one_observation_on_coupled_binary_pairs import coloring_gate
from compressing_restored_observations_on_a_signed_product_fiber import (
    ExcessDegree, Moments, RestoredObservations, boundary_layers)
from linear_couplings_of_hidden_quadratic_sat_factors import CoupledJoin
from one_observation_on_coupled_binary_pairs import ObservedPairs
from semilinear_shift_grouping import bits, independent, linear
from product_readout import moment, moment_masks


def chain(n,twist=False,*,mix=True,cycle=False,add_free=False,seed=809):
    rng = Random(seed)
    levels = 4*n+2
    labels = list(range(1,levels+1))
    p = Print(labels)
    p.begin()
    lhs = matrix(levels,rng) if mix else [1<<i for i in range(levels)]
    wires = [p.value([labels[i] for i in bits(mask)]) for mask in lhs]
    for i in range(n+1):
        a,b = wires[2*i:2*i+2]
        if cycle and i:
            p.parity([p.mul(a,b),wires[2*(i-1 if i>1 else n)]])
        else:
            p.gate((a,b),lambda x,y:not(x and y))
    flag = wires[0]
    for i in range(1,n+1):
        a,b = wires[2*i:2*i+2]
        v,w = wires[2*(n+i):2*(n+i)+2]
        p.parity([p.mul(flag,a),v])
        if i==1 and twist:
            b = wires[5]
        cancel=[p.mul(flag,wires[2*(i-1 if i>1 else n)])] if cycle else []
        p.parity([w,flag,a,p.mul(v,b),*cancel])
        flag = w
    probe = p.mul(wires[2*n+2],wires[2*n+6]) if n>=3 else None
    free = ()
    if add_free:
        free = tuple(p.site() for _ in range(4))
        labels.append(free[2])
        p.parity(free[:2])
        p.parity(free[2:])
    rng.shuffle(p.blocks[0])
    hidden = tuple(rng.sample(labels,len(labels)))
    def read(mask):
        return tuple(labels[i] for i in bits(mask))
    check = lhs[-1]^linear(lhs,sum(1<<(2*i) for i in range(n+1)))
    return hidden,p.blocks,read(lhs[-1]),read(check),wires,probe,free


def rejected(join,target):
    try:
        ObservedPairs(join,target,1)
    except ValueError as e:
        assert "radical" in str(e)
    else:
        raise AssertionError("accepted the nonlinear tap")


def pack(w):
    return 1 | sum(b<<i for i,b in w.items())


def check(n,cycle=False,add_free=False,seed=809):
    labels,blocks,live,forced,wires,probe,free=chain(n,cycle=cycle,add_free=add_free,seed=seed)
    read = RestoredObservations(labels,blocks,2)
    j = read.join
    assert j.ranks==(1,)*(n+1) and len(j.core.radical_steps)==2*n
    assert j.summary.free==j.core.free_radical_bits==int(add_free)
    for target in (live,forced):
        rejected(j,target)
    assert j.count()==(3*(2**n+1) if cycle else 3**(n+1))*4**add_free
    assert set(read.outcomes(live))==set(read.outcomes([probe]))=={0,1}
    assert set(read.outcomes(forced))=={0}
    if free:
        assert set(read.outcomes(free))=={0}
        for q in free:
            assert set(read.outcomes([q]))=={0,1}
    for w in read.witnesses:
        assert set(w)==read.labels and legal(blocks[0],w)
        a = [w[v] for v in wires[:2*(n+1):2]]
        assert sum(w[x] for x in live)%2==sum(a)%2
        if not cycle:
            assert w[probe]==a[0]*a[1]*a[2]*a[3]
    packed = [pack(w) for w in read.witnesses]
    assert len(independent(packed))==len(packed)
    if n<=5:
        # Independent solution census using the old backtrace. Compare the full raw affine hull.
        all_words = [j.unrank(i) for i in range(j.count())]
        assert all(legal(blocks[0],w) for w in all_words)
        expected = set()
        for state in product(range(4),repeat=n+1):
            if state[0]==3:
                continue
            if any(int(state[i]==3)!=(int(cycle)*(state[i-1 if i>1 else n]&1))
                   for i in range(1,n+1)):
                continue
            for pair in product((0,1),repeat=2*add_free):
                expected.add((state,pair))
        for w in all_words:
            state=tuple(w[wires[2*i]] | w[wires[2*i+1]]<<1 for i in range(n+1))
            expected.remove((state,tuple(w[x] for x in free[::2])))
        assert not expected
        all_packed = [pack(w) for w in all_words]
        assert len(independent(all_packed+packed))==len(independent(all_packed))==len(packed)
        rng = Random(771223)
        for _ in range(64):
            t = tuple(x for x in read.labels if rng.getrandbits(1))
            mask = sum(1<<x for x in t)
            assert set(read.outcomes(t))=={(z&mask).bit_count()%2 for z in all_packed}
    print("n,cycle,free",n,cycle,add_free,"clauses",len(blocks[0]),"width",j.width,
          "layers",len(j.core.radical_steps),"fiber,trial,basis",j.count(),len(read.points),len(packed))


def failure(n):
    labels,blocks,live,forced,wires,probe,free=chain(n,twist=True)
    try:
        RestoredObservations(labels,blocks,2)
    except ExcessDegree as e:
        bad = e
    else:
        raise AssertionError("compressed an actual cubic at degree two")
    j = CoupledJoin(labels,blocks)
    assert bad.layer==2 and len(bad.points)==8
    d = len(j.core.basis)
    actual = []
    masks = moment_masks(d,2)
    assert not reduce(xor,(moment(masks,t) for t in bad.points))
    for t in bad.points:
        w = j._restore(t,0)
        assert legal(blocks[0],w)
        actual.append(w)
    sound = list(boundary_layers(j,bad.points))[bad.layer-1]
    assert (reduce(xor,sound)>>bad.position)&1
    assert {sum(w[x] for x in forced)%2 for w in actual}=={0,1}
    print("first failed layer",bad.layer,"coordinate",bad.position,"certified by",len(actual),"actual words")


def exact_degree(n):
    # Evaluate directly on the Boolean cube before imposing the buddy constraints.
    def ambient(x):
        state = x&1
        for i in range(n):
            a,b = x>>(2*i+1)&1,x>>(2*i+2)&1
            state ^= (state&a&b)^a
        return state
    assert sum(map(ambient,range(1<<(2*n+1))))%2
    print("full top coefficient one in degree",2*n+1)


def tiny():
    for row,signs in [([(1,1,1),(-1,-1,-1)],set()), ([(1,1,1)],{1})]:
        reader = RestoredObservations((1,),[row])
        assert set(reader.outcomes([1]))==signs


def degree_controls():
    labels,blocks,_,_,wires,probe,_ = chain(3,mix=False)
    j = CoupledJoin(labels,blocks)
    few = [x for x in moment_masks(len(j.core.basis),3) if not j.network.q(x)]
    points = [j._restore(x,0) for x in few]
    assert len(few)==65 and all(w[probe]==0 and legal(blocks[0],w) for w in points)
    assert set(RestoredObservations(labels,blocks,2).outcomes([probe]))=={0,1}
    # A real four-dimensional cube in this fiber witnesses the missing top coefficient.
    targets = set()
    flags = []
    for k in range(j.count()):
        w = j.unrank(k)
        if not any(w[i] for i in wires[1:8:2]):
            targets.add(tuple(w[i] for i in wires[:8:2]))
            flags.append(w[probe])
    assert len(flags)==len(targets)==16 and sum(flags)==1
    print("degree-three representative list misses a private one on the 16-word cube")
    for n in (3,4):
        labels,blocks,marker=coloring_gate(n,list(combinations(range(n),2)))
        try:
            RestoredObservations(labels,blocks,2)
        except ExcessDegree as e:
            assert e.layer==2 and len(e.points)==8
        else:
            raise AssertionError("the nonlinear coloring flag passed the cap")
        j = CoupledJoin(labels,blocks)
        values = {j.unrank(k)[marker] for k in range(j.count())}
        assert values==({0,1} if n==3 else {0})
        print("coloring",n,"cap failed, actual marker outcomes",values)


if __name__=="__main__":
    tiny()
    degree_controls()
    for n,cycle,free in ((3,False,True),(5,False,False),(5,True,True),
                          (7,False,False),(10,True,False)):
        check(n,cycle,free)
    for n in (3,6):
        failure(n)
    exact_degree(7)
