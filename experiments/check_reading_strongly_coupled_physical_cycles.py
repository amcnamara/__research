"""Check original row queries, coupled mixed odds, exact read tradeoffs and the expander certificate."""

from fractions import Fraction as F
from itertools import combinations, product
from math import ceil
from random import Random
from types import SimpleNamespace

from crossed_control_rows_on_the_xor_path import CONTROLS
from reading_strongly_coupled_physical_cycles import CoupledRailOrder, certified_length, simple_margulis


def original_queries(rng):
    edges = ((0, 1, 1), (0, 2, 0), (0, 3, 1), (1, 2, 1), (2, 3, 0))
    q, b, rep = 4, 9, 2
    layout = CoupledRailOrder(q, edges, b, rep, 506, 4, 2)
    pairs = [(u+2*j ^ k, v+2*j ^ k) for u, v in layout.term_ports for j in range(rep) for k in (0, 1)]
    unary = [s+j for s, length in layout.unary_ranges for j in range(length)]
    explicit = layout.ring.layout(pairs, unary)
    positions = {0, 1, layout.ring.total-1, explicit.demand, 2*layout.ring.work}
    for edge in (2*layout.order.pair_work, 2*layout.order.cross_work, 2*layout.ring.work):
        positions.update(range(edge-3, edge+4))
    for _ in range(66):
        for start, end in ((0, 2*layout.order.pair_work), (2*layout.order.pair_work, 2*layout.order.cross_work),
                           (2*layout.order.cross_work, 2*layout.ring.work), (2*layout.ring.work, layout.ring.total)):
            positions.add(rng.randrange(start, end))
    for i in range(q):
        p = layout.query_address(i)
        positions.update(range(p-1,p+3))
    count = recovered = scores = 0
    for pos in positions:
        answers = {}
        for h in range(1 << q):
            site = layout.position_site(pos)
            switched = site is None or ((h >> (site//(2*b)) ^ site) & 1)
            idx = explicit.original(pos, bool(switched))
            assert explicit.position(idx, bool(switched)) == pos and layout.original(pos, h) == idx
            answers[h] = layout.row(pos, h)
            count += 1
        assert len(set(answers.values())) <= 2
        if len(set(answers.values())) == 2:
            owner = layout.position_site(pos)//(2*b)
            assert all(answers[h] == answers[(h >> owner & 1) << owner] for h in answers)
    for h in range(1 << q):
        asked = []
        def row(pos):
            asked.append(pos)
            return layout.row(pos, h)
        assert layout.complete_mask(row, range(q), None) == h and asked == [layout.query_address(i) for i in range(q)]
        recovered += len(asked)
        for word in range(1 << q):
            def z(site):
                return (word >> (site//(2*b)) ^ site) & 1
            physical = sum(z(s)*z(t) for s, t in pairs)
            physical += sum(z(s) for s in unary if (h >> (s//(2*b)) ^ s) & 1)
            assert layout.nominal_score(word, h) == physical
            for i, j, twist in edges:
                f = word & ~(1 << i) & ~(1 << j)
                mixed = sum(sign*layout.nominal_score(f | bits, h) for bits, sign in (
                    (0, 1), (1 << i, -1), (1 << j, -1), ((1 << i) | (1 << j), 1)))
                assert mixed == (-1 if twist else 1)*2*rep
                scores += 1
    return count, recovered, scores


def derivative_and_mixture():
    gammas = 0
    for lam in (F(1, 2**96), F(1, 2**113), F(1, 2**256), F(1, 2**500)):
        for phase in (0, 1):
            p = 2*lam/(1+lam)**2 if phase else lam/(1+lam)
            slope = (1-lam)/(1+lam) if phase else 1/(1+lam)
            u = 1-2*p
            gamma = 48*slope*u**23/sum(u**j for j in range(48))
            assert abs(gamma-1) < 192*lam and abs(gamma**2-1) < 576*lam
            gammas += 1
    # Two distinct phases and extensive positive and negative edges, with every four-word mixed odds checked.
    q, b = 5, 32
    edges = ((0,1,0), (0,3,1), (1,2,1), (2,3,1), (2,4,0), (3,4,0))
    layout = CoupledRailOrder(q, edges, b, 2, 506, 1, 1)
    mixed = 0
    for h in range(1 << q):
        base = [2**layout.nominal_score(w, h) for w in range(1 << q)]
        weights = [a*((83+((w ^ h) % 5))*F(11, 89)+(97+((13*w+h) % 9))*F(17, 103)) for w, a in enumerate(base)]
        for w in range(1 << q):
            for i, j, t in edges:
                f = w & ~(1 << i) & ~(1 << j)
                odds = F(weights[f]*weights[f | (1 << i) | (1 << j)], weights[f | (1 << i)]*weights[f | (1 << j)])
                assert (odds if t == 0 else 1/odds) > 8
                mixed += 1
    return gammas, mixed


def expansion():
    records = []
    for side in (2, 3, 4):
        q = side*side
        edges = simple_margulis(side)
        adjacent = [0]*q
        for i, j in edges:
            adjacent[i] |= 1 << j
            adjacent[j] |= 1 << i
        checked = 0
        universe = (1 << q)-1
        for mask in range(1, universe+1):
            if 2*mask.bit_count() <= q:
                cut = sum((vs & ~mask).bit_count() for i, vs in enumerate(adjacent) if mask >> i & 1)
                assert 20*cut >= mask.bit_count()
                checked += 1
        def balanced(removed):
            outside = universe ^ sum(1 << i for i in removed)
            while outside:
                seen = next_set = outside & -outside
                while next_set:
                    reached = 0
                    for i in range(q):
                        if next_set >> i & 1:
                            reached |= adjacent[i]
                    next_set = reached & outside & ~seen
                    seen |= next_set
                if 2*seen.bit_count() > q:
                    return False
                outside ^= seen
            return True
        least = next(s for s in range(q+1) if any(balanced(S) for S in combinations(range(q), s)))
        assert 161*least >= q
        records.append((q, len(edges), checked, least))
    return records


def cost_tradeoff(rng):
    q = 5
    edges = ((0, 1, 0), (1, 2, 1), (2, 3, 0), (3, 4, 1))
    class ExactMaskControl(CoupledRailOrder):
        def physical(self, hidden, **pins):
            return SimpleNamespace(prepare_sampler=lambda: lambda source: hidden)
    layout = ExactMaskControl(q, edges, 5, 1, 506, 1, 1)
    tests = mean_probes = 0
    words = range(1 << q)
    # Each target row is a strictly positive measure concentrated on its hidden orientation.
    laws = [[F(23**(q-(w ^ h).bit_count()), 24**q) for w in words] for h in words]
    for t in range(q+1):
        p = F(t, q)
        guesses = 1 << (q-t)
        for h in words:
            same = [g for g in words if (g ^ h) & ((1 << t)-1) == 0]
            hard = [sum(laws[g][w] for g in same)/guesses for w in words]
            exact = laws[h]
            mean = [p*x+(1-p)/(1 << q) for x in exact]
            for proposal, coefficient in ((hard, F(1, guesses)), (mean, p+(1-p)/(1 << q))):
                moment = sum(x*x/y for x, y in zip(exact, proposal))
                assert exact[h]**2/proposal[h] <= moment <= 1/coefficient
                assert all(a >= coefficient*x for x, a in zip(exact, proposal))
                tests += 1
            asked = []
            def read(pos):
                asked.append(pos)
                return layout.row(pos, h)
            out = layout.draw_with_reads(read, range(t), rng)
            assert len(asked) == t and (out ^ h) & ((1 << t)-1) == 0
            asked.clear()
            out = layout.draw_with_mean_reads(read, t, rng)
            assert len(asked) in (0, q) and (not asked or out == h)
            mean_probes += len(asked)
        # A value-dependent stopping rule and next position; its uniform-mask success obeys the expected-cost bound.
        correct = spent = 0
        for h in words:
            chosen = []
            observed = 0
            for step in range(t):
                available = [v for v in range(q) if v not in chosen]
                j = available[(observed+step) % len(available)]
                pos = layout.query_address(j)
                bit = layout.row(pos, h) == layout.ring.row(layout.order.original(pos))
                chosen.append(j)
                observed |= bit << j
                if bit and step >= 1:
                    break
            correct += observed == h
            spent += len(chosen)
        ave = F(spent, 1 << q)
        assert F(correct, 1 << q) <= (1-ave/q)/(1 << q)+ave/q
        assert correct <= 1 << t
    return tests, mean_probes


def original_certificates(rng):
    result = []
    for side in (3, 4, 15):
        q = side**2
        b = certified_length(q, 190)
        if side == 15:
            b *= q.bit_length()
        edges = [(i, j, (i+j)%2) for i, j in simple_margulis(side)]
        layout = CoupledRailOrder(q, edges, b, b//32, 200000, 190, 190)
        cert = layout.certificate()
        assert cert['error'] <= layout.replicas*cert['gain']/4
        assert cert['mixed'] >= 3*layout.replicas*cert['gain']/2
        assert min(cert['margins']) >= b*cert['gain']/3
        assert max(cert['roots']) <= F(1, (q+1)**3)
        h = rng.getrandbits(q)
        assert layout.complete_mask(lambda pos: layout.row(pos, h), range(q), None) == h
        # Exercise both ends, surplus equalities, and intervals on each side of both work boundaries.
        points = [0, 1, layout.ring.total-1, layout.ring.total-2, 2*layout.ring.work]
        for index in (2*layout.order.pair_work, 2*layout.order.cross_work):
            points.extend(range(index-2, index+3))
        for pos in points:
            assert 1 <= len(layout.row(pos, h)) <= 3
        result.append((q, len(edges), b.bit_length(), layout.ring.total.bit_length(), ceil(cert['mixed'])))
    return result


if __name__ == "__main__":
    print("indexed native rows, recovered actual sign queries and mixed score checks", original_queries(Random(2933)), flush=True)
    print("native derivative bounds and phase-summed four-word controls", derivative_and_mixture(), flush=True)
    print("vertices, simple edges, checked cuts and minimum balanced separators", expansion(), flush=True)
    print("hard/mean full moment comparisons and actual expected-budget probes", cost_tradeoff(Random(121242)), flush=True)
    print("original q, edges, half-length bits, row-count bits, ceil mixed margin", original_certificates(Random(41909)), flush=True)
