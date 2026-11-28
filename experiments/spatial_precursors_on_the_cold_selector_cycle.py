"""Exact clock, affine-address and microscopic vote controls for the cold precursor window."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import comb
from random import Random

from active_components_before_a_cold_pass import GENERATORS, IDENTITY, apply, compose
from cold_selector_core_histories import adjacency, core_of
from sampler_cut_mixtures import mgg_edges
from selector_votes_after_pin_reversal import mean, work_false


WINDOW = (F(3,10), F(8,15))
HORIZONTAL, VERTICAL = GENERATORS[:4], GENERATORS[4:]
LINEAR = tuple(GENERATORS[j] for j in (0,2,4,6))


def last_ring_integral(z_min, z_max):
    def primitive(z):
        return 14*z**4-28*z**5+20*z**6-5*z**7
    return primitive(z_max)-primitive(z_min)


def clock_controls():
    a = 338000
    tol = F(1,64)+F(66,100000)
    assert min(map(mean,WINDOW)) == F(16,125)
    slope = 2*F(16,125)-8*tol
    lowest = 4*F(16,125)-29*tol
    assert slope > 0 and lowest > F(39,1000)
    # ln(2) < 7/10, and ln(342/341) > 1/342.
    z = F(7,10)
    assert 1+z+z*z/2+z**3/6 > 2
    assert F(a,2*64**2) > 58*z and (a*lowest-1)/342 > 55*z
    assert 42*F(1,1 << 58)+F(1,1 << 55) < F(1,1 << 48)
    votes = 0
    for bits in product((0,1),repeat=8):
        if sum(bits) >= 4:
            continue
        for role,raw,gate,reward in product(("pin","clause","unused"),(0,1),(0,1),(0,1)):
            before = work_false(0,role,raw,gate,reward)
            after = work_false(1,role,raw,gate,reward)
            gain = len(after)-len(before)
            for strength in (3,4,17,40,512):
                contributions = [strength*(int(bit == 0)-int(bit == 1)) for bit in bits]
                change = len(before ^ after)+8*strength
                bound = (sum(contributions)+gain)*F(16,125)-change*tol
                assert bound >= (2*strength-2)*F(16,125)-(8*strength+5)*tol >= lowest
                votes += 1

    pmin,pmax = WINDOW
    sharp = last_ring_integral(1-pmax,1-pmin)
    original = last_ring_integral(F(9,50),F(71,72))
    assert sharp == F(1617993083,4374000000) and original > F(9758,10000)
    # Independently integrate each term of the binomial tail after expanding (1-z)^(8-j).
    for lo,hi in ((1-pmax,1-pmin),(F(9,50),F(71,72)),(F(1,5),F(4,5))):
        exact = 0
        for j in range(5,9):
            for k in range(9-j):
                d = j+k-1
                exact += (-1)**k*comb(8,j)*comb(8-j,k)*(hi**d-lo**d)/d
        assert exact == last_ring_integral(lo,hi)
    assert sharp > F(9,25) and 112*F(1,3)/30 > 1
    # 15 ln(3) - (33/256)(125+ln(4)) > 1/6 using the atanh series.
    log3_lower = 2*sum(F(1,2)**(2*j+1)/(2*j+1) for j in range(5))
    assert 15*log3_lower-F(33,256)*(125+2*z) > F(1,6)
    # A fixed phase tail beyond 4*zeta*N has an exponentially positive rate.
    assert 4*F(2,3)-2 > 0
    return votes,sharp,original


def comb_maps(length):
    """Parent and depth of the affine images in a horizontal spine with three leaf layers."""
    nodes = []
    spine = IDENTITY
    previous = None
    for _ in range(length):
        parent = len(nodes)
        nodes.append((previous,0,spine))
        prior = [parent]
        for depth,steps in enumerate((VERTICAL,HORIZONTAL,VERTICAL),1):
            children = []
            for v in prior:
                for step in steps:
                    children.append(len(nodes))
                    nodes.append((v,depth,compose(step,nodes[v][2])))
            prior = children
        previous = parent
        spine = compose(HORIZONTAL[0],spine)
    return nodes


def selected_comb(nodes, values, active):
    keep = {i for i,(_,d,_) in enumerate(nodes) if d == 0}
    for i,v in enumerate(values):
        if v in active:
            while i not in keep:
                keep.add(i)
                i = nodes[i][0]
    weight = sum(4-d for (_,d,_),v in zip(nodes,values) if v in active)
    count = sum(values[i] in active for i in keep)
    assert 4*count-len(keep) >= weight-sum(d == 0 for _,d,_ in nodes)
    return keep,count,weight


def comb_controls():
    rng = Random(115349)
    labels = unique_embeddings = selected = 0
    for length in (1,2,7,32,67):
        nodes = comb_maps(length)
        assert len({p for _,_,p in nodes}) == len(nodes)
        assert Counter(d for _,d,_ in nodes) == {0:length,1:4*length,2:16*length,3:64*length}
        assert all(a*d-b*c == 1 for _,_,(a,b,c,d,_,_) in nodes)
        labels += len(nodes)
        for side in (79,95,257,323,4093):
            for _ in range(11):
                root = (rng.randrange(side),rng.randrange(side))
                values = [apply(f,root,side) for _,_,f in nodes]
                if len(set(values)) != len(nodes):
                    continue
                unique_embeddings += 1
                active = {v for v in values if rng.randrange(12) == 0}
                keep,mass,score = selected_comb(nodes,values,active)
                assert all(parent is None or parent in keep for i in keep for parent in [nodes[i][0]])
                if score >= length:
                    assert 4*mass >= len(keep)
                    selected += 1
    assert selected > 10

    # A large independent activity set has no active 3-core. Check the root-average score
    # including collisions as addresses, then charge every colliding root as an exception.
    side,length = 61,2
    graph = adjacency(side**2,mgg_edges(side))
    independent = set()
    for v,row in enumerate(graph):
        if independent.isdisjoint(row):
            independent.add(v)
    assert len(independent)*9 >= side**2 and not core_of(graph,independent)
    active = {divmod(v,side) for v in independent}
    nodes = comb_maps(length)
    total = bad = marked = 0
    for root in product(range(side),repeat=2):
        values = [apply(f,root,side) for _,_,f in nodes]
        weight = sum(4-d for (_,d,_),v in zip(nodes,values) if v in active)
        total += weight
        if len(set(values)) != len(values):
            bad += 1
        elif weight >= length:
            keep,count,_ = selected_comb(nodes,values,active)
            assert 4*count >= len(keep)
            marked += 1
    assert total == 112*length*len(active)
    assert 111*(marked+bad) >= 112*len(active)-side**2
    assert marked > 0
    return labels,unique_embeddings,selected,(side**2,len(active),bad,marked)


def path_targets(size):
    count = (33*size+255)//256
    return tuple(256*j//33 for j in range(count))


def cone_controls():
    addresses = candidates = 0
    for h in (1,2,3,4):
        tips = [(IDENTITY,None)]
        for _ in range(h):
            tips = [(compose(step,f),i) for f,prior in tips for i,step in enumerate(LINEAR)
                    if prior is None or i != (prior ^ 1)]
        assert len(tips) == 4*3**(h-1)
        for length in (7,8,19,64,129):
            targets = set(path_targets(length))
            assert max(targets) < length
            projected = set()
            for f,end in tips:
                candidates += 1
                for j in range(length):
                    f = compose(LINEAR[end],f)
                    if j not in targets:
                        continue
                    star = {f}.union(compose(step,f) for step in GENERATORS)
                    assert len(star) == 9
                    keys = {p[:4] for p in star}
                    assert len(keys) == 5 and projected.isdisjoint(keys)
                    projected.update(keys)
                    addresses += len(star)
    for length in range(1,4097):
        m = len(path_targets(length))
        assert 256*(m-1) < 33*length <= 256*m
        assert F(1,8)*length <= F(32,33)*m
        assert all(b-a >= 7 for a,b in zip(path_targets(length),path_targets(length)[1:]))
    return candidates,addresses,4096


def conditional_paths():
    """Check multiplicative failure certificates under shared, history-dependent controls."""
    limit = F(1,8)
    comparisons = 0
    for hidden in (0,1):
        masses = {():F(1)}
        for i in range(8):
            nxt = {}
            for history,mass in masses.items():
                chance = limit*F(1+((i+sum(history)+hidden)%3),3)
                nxt[history+(1,)] = mass*chance
                nxt[history+(0,)] = mass*(1-chance)
            masses = nxt
        for mask in range(256):
            prob = sum(p for x,p in masses.items() if all(x[i] for i in range(8) if mask >> i & 1))
            assert prob <= limit**mask.bit_count()
            comparisons += 1
    # A toy exact batch uses two 4-site paths, with separate time marks but correlated errors.
    for t in range(1,5):
        both = sum(p for x,p in masses.items() if sum(x[:4])>=t and sum(x[4:])>=t)
        assert both <= (comb(4,t)*limit**t)**2
        comparisons += 1
    return comparisons


if __name__ == "__main__":
    print("literal antialignment controls and independent clock integrals",*clock_controls())
    print("affine comb labels, generic embeddings, selected combs, independent-set control",*comb_controls())
    print("tree cones, disjoint affine star addresses, rounded target lengths",*cone_controls())
    print("joint rare-path failure certificates",conditional_paths())
