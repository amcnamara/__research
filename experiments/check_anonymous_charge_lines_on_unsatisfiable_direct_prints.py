"""Direct activations. Use the writer's variable names only for verification."""
from itertools import product
import sys

from both_demand_kernels_without_color_or_link_indices import observed
from check_both_alignments_on_dense_signed_placements import extend
from check_both_dense_kernels_from_all_untyped_labels import labels, verifier
from check_shifted_ternary_planes_without_a_packet_index import printed
from joint_cover_on_reindexed_demand_checks import assignment, basis
from one_pair_of_signed_demand_matrices_for_every_formula_size import Printed, Support, Queries


def affine_vectors(a,q):
    n = len(a.groups)
    augmented = [tuple(r)+(c,) for r,c in zip(a.checks[q],a.constants[q],strict=True)]
    ker = basis(q,augmented,n+1)
    if not ker or not ker[-1][-1]:
        return
    assert ker[-1][-1]==1 and all(not v[-1] for v in ker[:-1])
    for c in product(range(q),repeat=len(ker)-1):
        yield tuple((x+sum(k*v[i] for k,v in zip(c,ker[:-1],strict=True)))%q
                    for i,x in enumerate(ker[-1][:-1]))


def choices(a):
    # Exponential search in the two nullities. No assumptions about signs.
    for x,y in product(affine_vectors(a,3),affine_vectors(a,5)):
        if all(i or j for i,j in zip(x,y,strict=True)):
            yield tuple((10*i+6*j)%15-1 for i,j in zip(x,y,strict=True))


def small(joiner):
    kernel = Queries({q:((1,0),(0,1)) for q in (3,5)},{3:(0,1),5:(4,0)},1,2)
    host = Support(kernel,((1,),))
    for mask in (0,1):
        p = Printed(host,mask,query=0,mode="direct")
        h,ctrl = printed(p,716191)
        forms = labels(h)
        print("direct",mask,len(forms),p.sizes())
        assert p.sizes()[2]==len(forms)
        del h
        stats = {}
        reports = observed(forms,ctrl[1]^1,direct=True,joiner=joiner,stats=stats)
        print(stats)
        for visible,a in enumerate(reports):
            options = list(choices(a))
            words = [assignment(a.groups,d) for d in options]
            b = visible^1
            print("trial",mask,b,options)
            assert len(words)==int(not mask and not b)
            selected = verifier(p,ctrl,forms,a,b)
            for chosen in words:
                _,count = extend(p,b,{j:chosen[i]^v for i,(j,v) in selected.items()})
                assert count==p.sizes()[1]


if __name__=="__main__":
    small(sys.argv[1])
