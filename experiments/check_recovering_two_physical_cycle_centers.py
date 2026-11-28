"""Check native pair signs, signed cut certificates, row transcripts and original-strength margins."""

from bisect import bisect_right
from collections import Counter
from fractions import Fraction as F
from random import Random
from itertools import product

from check_crossed_control_rows import CrossTransfer
from crossed_control_rows_on_the_xor_path import CONTROLS
from distant_matching_signed_reference import adjacency, ball
from planar_rewards_from_printed_rows import read_groups, recover
from reading_strongly_coupled_physical_cycles import certified_length
from recovering_two_physical_cycle_centers import PairOnlyCycleOrder, frustrated_square_walk, minority_certificate, signed_center


def score(rewards, x):
    return sum(m for (i,j,t),m in rewards.items() if (x >> i ^ x >> j) & 1 == t)


def signed_rewards(edges, copies=1):
    result = Counter()
    for i,j,t,w in edges:
        result[i,j,t] += w*copies
    return result


def cut_controls(rng):
    cuts = poles = 0
    for side in (2,4):
        q = side**2
        full = (1 << q)-1
        base = signed_rewards(frustrated_square_walk(side, 0, distant_radius=0))
        table = [score(base, w) for w in range(1 << q)]
        assert table.count(max(table)) == 2 and table[0] == table[full] == max(table)
        assert sum(base.values())-table[0] == q//2
        for word, value in enumerate(table):
            size = word.bit_count()
            assert q*(table[0]-value) >= 12*size*(q-size)
            cuts += 1
        signings = list(range(full+1)) if side == 2 else [rng.getrandbits(q) for _ in range(9)]
        for h in signings:
            copies = rng.randint(1,19)
            edges = frustrated_square_walk(side, h, distant_radius=0)
            rewards = signed_rewards(edges, copies)
            pole, degree = signed_center(q, rewards, 12*copies)
            assert pole in (h, h ^ full) and max(degree) <= 65*copies
            for x in (range(1 << q) if side == 2 else [rng.getrandbits(q) for _ in range(100)]):
                assert score(rewards, x) == copies*table[x ^ h]
            poles += 1
    try:
        signed_center(4, Counter({(0,1,0):1, (2,3,1):1}), 1)
    except ValueError:
        pass
    else:
        raise AssertionError("a disconnected graph acquired a signed expansion certificate")
    return cuts, poles


def query_controls(rng):
    q = 4
    edges = frustrated_square_walk(2, 0, distant_radius=0)
    scaffold = PairOnlyCycleOrder(q,edges,2,507,3,2)
    layouts = [scaffold.switched(h) for h in range(0, 1 << q, 2)]
    addresses = {0,1,2}
    for pos in (2*scaffold.order.pair_work, 2*scaffold.ring.work, scaffold.ring.total-2):
        addresses.update(i for i in range(pos-3, pos+4) if 0 <= i < scaffold.ring.total)
    for lo,hi in ((0,2*scaffold.order.pair_work), (2*scaffold.order.pair_work,2*scaffold.ring.work),
                  (2*scaffold.ring.work,scaffold.ring.total)):
        addresses.update(rng.randrange(lo,hi) for _ in range(192))
    for off in scaffold.term_offsets[:-1]:
        p = 8*CONTROLS**2*off
        addresses.update((p,p+1,p+2,p+3))
    observed = {pos: [] for pos in addresses}
    printed = groups = probes = 0
    for idx, layout in enumerate(layouts):
        h = 2*idx
        pairs = []
        for k,(left,right) in enumerate(layout.term_ports):
            for j in range(layout.term_offsets[k+1]-layout.term_offsets[k]):
                for mate in (0,1):
                    pairs.append(((left+2*j)^mate,(right+2*j)^mate))
        original = layout.ring.layout(pairs,())
        for pos in addresses:
            j = original.original(pos)
            assert layout.order.original(pos) == j and original.position(j) == pos
            observed[pos].append(layout.row(pos))
            printed += 1
        first, last = layout.matchings()
        # Reverse and reorder layers, changing their scan representation while preserving the sites.
        first_layer = [((v,u),6) for u,v in reversed(first)]
        last_layer = [((v,u),6) for u,v in reversed(last)]
        raw = read_groups(layout.ring,layout.row)
        assert raw == (pairs,[])
        recovered = recover(layout.width, first_layer,last_layer,raw)
        assert (recovered.bits,recovered.unary) == (q,{})
        assert recovered.pairs == signed_rewards(layout.edges,2) == scaffold.rewards_from_rows(layout.row)
        groups += len(raw[0])
        for t in range(q):
            class GuessBits:
                def __init__(self, word):
                    self.word = word
                    self.used = 0
                def randrange(self, stop):
                    assert stop == 2
                    b = self.word >> self.used & 1
                    self.used += 1
                    return b
            guessed = set()
            for u in range(1 << (q-1-t)):
                used = []
                def row(pos):
                    used.append(pos)
                    return layout.row(pos)
                bits = GuessBits(u)
                result = scaffold.guess_switch(row,t,bits)
                assert len(used) == len(set(used)) == t and bits.used == q-1-t
                assert all(scaffold.switched(result).row(pos) == layout.row(pos) for pos in used)
                guessed.add(result)
                probes += len(used)
            assert h in guessed and len(guessed) == 1 << (q-1-t)
    for pos,answers in observed.items():
        if pos < 2*scaffold.order.pair_work and pos % 4 == 1:
            k = bisect_right(scaffold.term_offsets, pos//(8*CONTROLS**2))-1
            i,j,_,_ = edges[k]
            fibers = {}
            for idx,row in enumerate(answers):
                parity = (2*idx >> i ^ 2*idx >> j) & 1
                assert fibers.setdefault(parity,row) == row
            assert fibers[0] != fibers[1]
        else:
            assert len(set(answers)) == 1
    return printed,groups,probes


def complete_center_odds():
    """Reverse the two whole pair blocks in a four-site literal transfer with both selectors free."""
    checked = 0
    for direction,pairs in ((1,((0,2),(1,3))),(-1,((1,3),(0,2)))):
        values = Counter()
        for selectors in product(range(2),repeat=2):
            transfer = CrossTransfer(selectors)
            for x,y in product(range(2),repeat=2):
                values[x,y] += transfer.mass(x,y,pairs,True)
                checked += 1
        def directed(num, den):
            return F(num,den)-1 if direction == 1 else F(den,num)-1
        center = directed(values[1,1], values[0,0])
        first = directed(values[1,0]+values[1,1], values[0,0]+values[0,1])
        second = directed(values[0,1]+values[1,1], values[0,0]+values[1,0])
        assert F(27,10**15) < min(first,center) <= max(first,center) < F(271,10**16)
        assert F(9,10**21) < second < F(1,10**20)
    return checked


def original_controls(rng):
    records = []
    for side,radius in ((4,0),(8,1),(12,1)):
        q = side**2
        h = rng.getrandbits(q)
        edges = frustrated_square_walk(side,h,distant_radius=radius)
        if radius:
            support = [(i,j) for i,j,_,_ in edges]
            graph = adjacency(q,support)
            last = support[-q//2:]
            assert len({v for e in last for v in e}) == q and not (set(last) & set(support[:-q//2]))
            for i,j in last:
                assert j not in ball(graph,i,radius,skip=(i,j))
        replicas = certified_length(q,190)
        layout = PairOnlyCycleOrder(q,edges,replicas,200000,190,190)
        rewards = layout.rewards_from_rows(layout.row)
        assert rewards == signed_rewards(edges,replicas)
        pole, degree = signed_center(q,rewards,12*replicas)
        assert pole in (h, h ^ ((1 << q)-1))
        data = minority_certificate(layout.ring,190,layout.lengths,degree,12*replicas)
        assert 130*data['local'] <= data['gain']/4 and data['majority'] <= data['gain']/4
        assert min(data['margins']) >= 5*replicas*data['gain']
        assert max(data['upper']) <= 262*replicas*data['gain']
        assert max(data['roots']) <= F(1,(q+1)**3)
        guessed = layout.guess_switch(layout.row, q-1, rng)
        assert guessed == 0
        records.append((q,len(edges),q//2,min(data['margins']).__floor__(),layout.ring.total.bit_length()))
    return records


if __name__ == '__main__':
    print("checked all cuts, recovered switched poles", cut_controls(Random(57322)),flush=True)
    print("indexed literal comparisons, decoded pair groups, actual tree probes", query_controls(Random(31743)),flush=True)
    print("full transfer entries on the two orders favoring opposite orientations", complete_center_odds(),flush=True)
    print("original cycles, weighted groups, adverse pairs, minimum log margin, row-count bits",
          original_controls(Random(93824)),flush=True)
