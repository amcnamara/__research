"""Literal switched fibers, marked Fourier preparations and exact query-cost controls."""

from fractions import Fraction as F
from itertools import product
from math import comb, prod
from random import Random

from check_sat_loss_at_five_row_junctions import clause_weight, literal_masks, loss, print_native
from microscopic_output_from_signed_row_queries import (
    ProjectedRows, WalshPacket, degree_interval, native_packet, physical_word, private_fields,
    signs, summarized_weights,
)


PENALTY = F(1, 1 << 256)
FLOORS = (
    (209182947906, 393748810163, 537610329179, 576986754966),
    (229527678276, 412152042105, 557210047510, 598926380368),
)


def original_energy(raw, private, decorated):
    before = 0
    value = 0
    for site in range(3):
        after, gate, helper = (private >> i & 1 for i in range(3))
        truth = raw >> site & 1
        change = before ^ after
        value += change*(2-truth-gate) + int(truth == gate == helper == 0)
        if decorated:
            value += int(before == after == (private >> 3 & 1))
        private >>= 3+int(decorated)
        before = after
    return value+int(before == 0)


def literal_checks(decorated, packet):
    energies = [tuple(original_energy(y,z,decorated) for y in range(8))
                for z in range(len(packet.heights))]
    highest = max(map(max,energies))
    for z, row in enumerate(energies):
        field = private_fields(z,decorated)
        assert packet.heights[z] == tuple(1 << (128*(highest-e)) for e in row)
        for y in range(8):
            assert row[y]-row[7] == sum(d for j,d in enumerate(field) if not (y >> j & 1))
    checks = 0
    for switch, anchor in product(range(8), range(2)):
        clause = tuple((-1 if switch >> j & 1 else 1)*(j+1) for j in range(3))
        _, _, blocks = print_native([clause],decorated)
        masks = literal_masks(blocks[0])
        for z, row in enumerate(energies):
            base = physical_word((0,),(z,),anchor,decorated)
            for x in range(8):
                assert loss(masks,base | x) == row[x ^ switch]
                checks += 1
    # The shared anchor and name offsets on a nontrivial, switched connected print.
    rng = Random(38)
    for n in (2,5,17):
        switch = [rng.randrange(8) for _ in range(n)]
        clauses = [tuple((3*i+j+1)*(-1 if w >> j & 1 else 1) for j in range(3))
                   for i,w in enumerate(switch)]
        anchor_name, last, blocks = print_native(clauses,decorated)
        assert anchor_name == 3*n+1 and last == anchor_name+n*(10+3*int(decorated))
        masks = list(map(literal_masks,blocks))
        for anchor in range(2):
            for _ in range(16):
                raw = [rng.randrange(8) for _ in switch]
                private = [rng.randrange(len(energies)) for _ in switch]
                word = physical_word(raw,private,anchor,decorated)
                assert [loss(m,word) for m in masks] == [energies[z][x^w]
                        for x,z,w in zip(raw,private,switch)]
                checks += n
    return checks


def algebraic_rate(decorated, root_t):
    t = root_t**2
    a, g = [], []
    for b in (0,1):
        factor = (2 if b else 1+t) if decorated else 1
        aa = gg = 0
        for r,h in product(range(2),repeat=2):
            d = b+int(r == h == 0)
            weight = factor*t**(b*(1-r))
            aa += weight*(1+t**d)
            gg += weight*(1+root_t**d)**2
        a.append(aa)
        g.append(gg)

    def path(x,y):
        return t*(x**3+3*x*y**2)+3*x*x*y+y**3

    return 1-F(path(*g),8*path(*a))


def cost_checks(decorated, packet):
    scaled = []
    for j in range(4):
        groups = summarized_weights(packet,lambda z: private_fields(z,decorated)[:j])
        assert len(groups) == 3**j
        lo,hi = degree_interval(groups.values())
        floor = FLOORS[decorated][j]
        assert F(floor,10**12) < lo <= hi < F(floor+1,10**12)
        scaled.append(floor)
    full = summarized_weights(packet,lambda z: private_fields(z,decorated))
    assert len(full) == 27
    # Kernel to recover all labels z at fixed field. Monomials agree at every raw value.
    for z,row in enumerate(packet.weights):
        merged = full[private_fields(z,decorated)]
        assert all(v*merged[7] == row[7]*w for v,w in zip(row,merged))
    cold = (F(697,1208),F(781,1304))[decorated]
    assert algebraic_rate(decorated,F(0)) == cold
    assert packet.rate == algebraic_rate(decorated,F(1,1 << 128))
    assert 0 < cold-packet.rate < F(1,1 << 127)
    h = [clause_weight(tuple(y >> j & 1 for j in range(3)),PENALTY,decorated)
         for y in range(8)]
    assert all(w*sum(h) == a*packet.total for w,a in zip(packet.raw_weights,h))
    p0 = h[0]/sum(h)
    assert (1 << 240)*8*p0 < 1
    # The classical zero-read submeasure exhausts each y=0 atom, for every switch.
    residual = sum(v-row[0] for row in packet.weights for v in row)
    assert all(min(row) == row[0] for row in packet.weights)
    assert F(residual,packet.total) == 1-8*p0
    # An exact draw also realizes the rare (2,2,2) slice.
    weight = full[(2,2,2)]
    assert all(F(w,weight[7]) == PENALTY**(2*(3-y.bit_count())) for y,w in enumerate(weight))
    exact_bound = 1-((1+PENALTY)**2/(1+PENALTY**2))**3/8
    assert F(874,1000) < exact_bound < F(7,8)
    return scaled


def ground_state_checks():
    rng = Random(6157)
    for _ in range(240):
        v = [rng.randrange(1,20) for _ in range(8)]
        a = [rng.randrange(-12,13) for _ in range(8)]
        f = [1-F(sum(v),8*w) for w in v]
        kinetic = sum(x*x for x in a)-F(sum(a)**2,8)
        square_sum = sum(v[i]*v[j]*(F(a[i],v[i])-F(a[j],v[j]))**2
                         for i,j in product(range(8),repeat=2))/16
        assert kinetic-sum(x*x*b for x,b in zip(a,f)) == square_sum


def direct_fourier(packet,raw,private,switch,cap):
    amplitude = 0
    for masks in product(range(8),repeat=len(raw)):
        if sum(bool(m) for m in masks) <= cap:
            amplitude += prod(packet.coefficients[z][m]*signs(m,x^w)
                              for m,x,z,w in zip(masks,raw,private,switch))
    return amplitude


def preparations():
    # Two private values give signed local Fourier coefficients, including zero entries.
    packet = WalshPacket(((1,2,4,1,3,5,1,1),(2,1,2,7,2,1,2,7)))
    checks = 0
    for count in (1,2):
        for cap in range(count+1):
            prep = ProjectedRows(packet,count,cap)
            assert prep.retained == sum(comb(count,j)*packet.rate**j*(1-packet.rate)**(count-j)
                                        for j in range(cap+1))
            # Check the actual rotation tree coefficients and packed query phases.
            for labels in product(range(16),repeat=count):
                zs = tuple(u >> 3 for u in labels)
                masks = tuple(u & 7 for u in labels)
                if sum(bool(m) for m in masks) > cap:
                    continue
                budget = cap
                branches = F(1)
                for i,(z,m) in enumerate(zip(zs,masks)):
                    lo,hi = prep.branch_weights(count-i,budget)
                    mark = bool(m)
                    branches *= F((lo,hi)[mark],lo+hi)
                    tree = packet.local_tree(mark)
                    assert all(all(p == a+b for p,a,b in zip(level,child[::2],child[1::2]))
                               for level,child in zip(tree,tree[1:]))
                    branches *= F(tree[-1][8*z+m],tree[0][0])
                    budget -= mark
                assert branches == F(prod(packet.coefficients[z][m]**2 for z,m in zip(zs,masks)),
                                     prep.norm)
                schedule = prep.query_schedule(masks)
                assert len(schedule) == cap
                for switch in product(range(8),repeat=count):
                    assert prod(signs(m,switch[j]) for j,m in schedule) == prod(map(signs,masks,switch))
                    checks += 1
            for switch in {(0,)*count,tuple(range(3,3+count))}:
                total = 0
                for private in product(range(2),repeat=count):
                    for raw in product(range(8),repeat=count):
                        prob = prep.probability(raw,private,switch)
                        amp = direct_fourier(packet,raw,private,switch,cap)
                        assert prob == F(amp*amp,8**count*prep.norm)
                        total += prob
                        if cap == count:
                            assert prob == F(prod(packet.weights[z][x^w]
                                              for x,z,w in zip(raw,private,switch)),packet.total**count)
                        checks += 1
                assert total == 1
    return checks


def physical_readouts(packet):
    raw = packet.raw_packet(48)
    lo,hi = degree_interval((packet.raw_weights,))
    assert abs(raw.rate-(lo+hi)/2) < F(1,1 << 48)
    rng = Random(3074)
    checks = 0
    for current in (packet,raw):
        for n in (1,3,11):
            for cap in (0,min(n,3),n):
                prep = ProjectedRows(current,n,cap)
                assert prep.retained == sum(comb(n,j)*current.rate**j*(1-current.rate)**(n-j)
                                            for j in range(cap+1))
                for _ in range(4):
                    x = [rng.randrange(8) for _ in range(n)]
                    z = [rng.randrange(len(current.weights)) for _ in range(n)]
                    w = [rng.randrange(8) for _ in range(n)]
                    prob = prep.probability(x,z,w)
                    assert prob == prep.probability([a^b for a,b in zip(x,w)],z,[0]*n)
                    if cap == n:
                        assert prob == F(prod(current.weights[a][b^c] for a,b,c in zip(z,x,w)),
                                         current.total**n)
                    checks += 1
    return checks


def main():
    ground_state_checks()
    print("ground-state identities",240,"rotation, phase and complete joint controls",preparations())
    for d in (False,True):
        packet = native_packet(d)
        print("decorated",d,"literal signed block scores",literal_checks(d,packet),
              "query rates in trillionths",cost_checks(d,packet),
              "physical Fourier readouts",physical_readouts(packet))
    n,cap = 256,102
    def retained(a):
        return sum(comb(n,j)*F(a,100)**j*F(100-a,100)**(n-j) for j in range(cap+1))
    assert 1-retained(23) < F(1,1 << 30) and retained(57) < F(1,1 << 24)
    print("at 102/256 queries, projected raw discarded mass < 2^-30, full retained mass < 2^-24")


if __name__ == "__main__":
    main()
