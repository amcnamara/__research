"""Verify fixed comparison schedules and a price per vertex, before expanding copies."""

from fractions import Fraction as F
from math import prod
from random import Random

from check_a_marked_pair_on_two_numbered_seven_regular_prisms import example
from check_regular_slot_prices_at_a_single_prism_rotation import mass_table,vacancy
from check_unit_degree_seven_at_a_both_absent_prism_rotation import certified
from estimating_regular_prism_pressure_at_fixed_vacancy_queries import Grid,ports,order
from pricing_a_single_silent_rotation_on_seven_regular_conflicts import R,ratio


def finite_batch():
    # Compare one grid of genuine arm choices at each of the two first cut tables.
    jobs = 0
    for cliques in (False,True):
        g = example(cliques)
        first = (0,7)
        edges = [first]+[e for e in order(g) if set(e)!=set(first)]
        possibilities = ports(g,edges,0)
        vac = [vacancy(s) for s in possibilities]
        ground = mass_table(g,*first)
        a,b,c,d = ground
        chosen = (a+b+c)/(a+R*(b+c)+R**2*d)
        for slack in (None,F(1,256)):
            grid = Grid(32,slack,2)
            depth,cut,n = grid.experiment()
            slots = [(j,z,q) for j,s in enumerate(possibilities)
                     for z,q in zip(grid.thresholds(),grid.queries(s),strict=True)]
            base = F(1,4)+F(1,1024) if slack is None else F("0.29533745")-slack/2
            for positive in (False,True):
                replies = []
                for j,z,q in slots:
                    x = vac[j]
                    lo,hi = certified(x/(1+q.arm.odds())**5,q.levels)
                    if positive:
                        count = min(n,int((lo+base)*n))
                    else:
                        count = max(0,-int((-(hi-base)*n)//1))
                    if abs(x-z)>=grid.step:
                        assert (x>z)==(count<n*cut)
                    replies.append(count)
                r = grid.decode(replies)
                assert abs(r-chosen)<=90*grid.step
                print("cliques, depth, upward, true ratio, recovered",cliques,depth,
                      int(positive),float(chosen),float(r),flush=True)
            jobs += len(slots)
    print("generated grids, fixed comparisons",4,jobs)


def positions(cliques):
    # For a full-sized grid enumerate only the possible numbers of higher answers.
    # At most two transitions are ambiguous per probe. Sample positions first.
    g = example(cliques)
    edges = order(g)
    budget = F(1)
    n = 1024
    grid = Grid(4096,None,n)
    bits = (100*len(edges)).bit_length()
    rng = Random(564)
    idx = [rng.getrandbits(bits)%len(edges) for _ in range(n)]
    values = {}
    for i in set(idx):
        rows = []
        for s in ports(g,edges,i):
            v = vacancy(s)
            lo = sum(z<=v-grid.step for z in grid.thresholds())
            hi = sum(z<v+grid.step for z in grid.thresholds())
            assert hi-lo<=2
            rows.append((lo,hi))
        # Force the two extremes and certify both cut ratios by the proved bound.
        left = [grid.combine(a) for a,_ in rows]
        right = [grid.combine(b) for _,b in rows]
        values[i] = ratio(*left),ratio(*right)
        assert all(F(1,4)<=x<=F(5,4) for x in values[i])
    z = 57 if cliques else 255
    for b in range(2):
        r = prod(values[i][b] for i in idx)
        a = (1+R**7)**(2*n)*r**7
        # A multiplicative error 2 over the full fourteen vertices costs
        # less than 1/14 in pressure. Compare integers without logarithms.
        assert F(z,2)**(2*n)<a**len(g)<(2*z)**(2*n)
    assert budget>F(1,14)
    print("full grid, cliques, positions, unique, fresh per comparison",cliques,n,
          len(values),grid.experiment()[2],flush=True)


if __name__=="__main__":
    finite_batch()
    positions(False)
    positions(True)
