"""Every growing Fano row meets the inter-cluster constraints. Compare exact acquired samplers."""

from itertools import combinations
from random import Random

from branching_syndrome_tables_on_the_measured_sat_prism import BranchShore
from check_fano_ports_on_branching_measured_prisms import port_instance, split_witness, typed
from check_received_binary_feature_words_on_a_planar_sat_prism import expect_error
from conditioned_cyclic_planar_sat_spin_words import assignment_syndrome
from planar_matchings_with_parities_on_reused_prism_ports import (
    PlaneShore, recovered_rows, reduce_equations, unconditioned_ports,
)
from readout_frontier import basis_insert
from signed_prism_ports_as_general_perfect_matchings import GeneralShore


def local_bounds():
    total = 0
    for t in range(3,6):
        # All coordinate sums on one, two or three sites have at most two uses.
        # Enumerate possible independent lists of row restrictions to the cluster.
        maxima = 0
        for length in range(1,4):
            for picks in combinations(range(1,1<<t),length):
                basis = {}
                if not all(basis_insert(basis,x) for x in picks):
                    continue
                total += 1
                if all(sum((x&y).bit_count()%2 for x in picks)<=2
                       for y in range(1,1<<t) if y.bit_count()<=3):
                    maxima = max(maxima,length)
        assert maxima==2
    print("Independent row restrictions tested through rank three",total,flush=True)


def control():
    # The earlier planar matching procedure already covers each of the compact controls.
    for h,t,d,only in [(0,1,4,False),(1,1,4,True)]:
        for seed in range(100):
            job = port_instance(h,t,d,roots_only=only,seed=seed)
            rng = Random(91+seed)
            rng.shuffle(job.rows)
            law,old,logical,fiber = typed(job,0)
            model = BranchShore(law,old,fiber,2)
            assert model.width == 2
        job = port_instance(h,t,d,roots_only=only)
        for rhs in range(2):
            law,old,logical,fiber = typed(job,rhs)
            other = PlaneShore(law,old,logical)
            new = BranchShore(law,old,fiber,2)
            assert other.mass()==new.count and other.signed.rank==3
            print("Prior planar count, order, rank, sign",new.count,len(other.graph),
                  other.signed.rank,rhs,flush=True)


def linked():
    for h,t in [(1,3),(2,4),(3,3),(4,4),(5,3)]:
        job = port_instance(h,t,2*h+3,linked=True)
        assert job.nodes % t == 0
        clusters = job.nodes//t
        for start in range(0,job.nodes,t):
            # Every cluster row is used on another cluster as well.
            mask = ((1<<t)-1)<<start
            for v in range(start,start+t):
                assert any(v in link and any(not (mask>>u)&1 for u in link) for link in job.links)
        positions = {v:i for i,v in enumerate(job.columns)}
        for u in range(0,job.nodes,t):
            for size in range(1,4):
                for triple in combinations(range(u,u+t),size):
                    assert sum(1<<i for i in triple) in positions
        # Retaining exactly two check rows in every cluster attains the support bound.
        omit = sum(1<<(u+i) for u in range(0,job.nodes,t) for i in range(2,t))
        assert all((column&~omit).bit_count()<=2 for column in job.columns)
        assert omit.bit_count() == (t-2)*clusters
        for rhs in (0,1):
            law,old,logical,fiber = typed(job,rhs)
            model = BranchShore(law,old,fiber,2*t)
            assert model.count
            assert all(len(row)==1<<w for row,w in zip(model.tables,model.cuts.widths,strict=True))
            assert assignment_syndrome(fiber.columns,model.unrank(model.count//2))==fiber.target
            if h<=2:
                expect_error(lambda: GeneralShore(law,old,logical),"more than two")
                tabs,roots,checks = recovered_rows(law,old,logical)
                ports,_ = unconditioned_ports(tabs,roots)
                rank = reduce_equations(ports.graph,ports.taps,checks)[2]
                assert rank==job.nodes and rank>(len(ports.graph)+len(tabs)).bit_length()
                expect_error(lambda: PlaneShore(law,old,logical),"parity rank")
                print("Earlier planar rank and budget",rank,(len(ports.graph)+len(tabs)).bit_length())
        order = list(range(len(job.columns)))
        for j in range(8):
            Random(734+j).shuffle(order)
            split_witness(job,h,t,order)
        print("Linked h, t, edges, width, max sums, min width in every order, sharp extra rank",
              h,t,len(law.ends),model.width,max(map(len,model.tables)),h*((t+1)//2),
              omit.bit_count(),flush=True)


if __name__=="__main__":
    local_bounds()
    control()
    linked()
