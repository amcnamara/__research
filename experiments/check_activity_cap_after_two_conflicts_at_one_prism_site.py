"""Exact fixed-scope price of incident rather than separated port reversals."""

from fractions import Fraction as F
from itertools import product

from check_mixed_private_gates_on_the_numbered_prism import refused,shape,source
from mixed_private_gates_from_received_prism_observations import eliminate_private,group_core
from perfect_matchings_in_received_exact_one_prism_ports import port_tables,remove_forced
from scaling_conflicting_ports_in_the_numbered_prism import ScaledShore,scaled_tables
from two_unmeasured_sat_names_in_a_parsimonious_prism import ThreeFillShore


def run():
    reference=None
    even=[]
    for count in range(3):
        job,_=source(tilt=0,switched=count>0)
        if count==2:
            # Second shared pair. Reverse the left primary and make its private comparison equal.
            tests=list(job.checks)
            for i in (-16,-14):
                a,b,x=tests[i]
                tests[i]=a,b,x^1
            job.checks=tuple(tests)
        if reference is None:
            reference=job
        assert job.probe==reference.probe
        assert tuple(q[:2] for q in job.checks)==tuple(q[:2] for q in reference.checks)
        assert sum(a!=b for a,b in zip(job.checks,reference.checks,strict=True))==(0,1,3)[count]
        law,old,t=shape(job)
        assert ThreeFillShore(law,old^((1<<law.n)-1),t).count==0
        bins=[ThreeFillShore(law,old,t+((None,1<<job.probe[0],bit^job.probe[1]),)).count
              for bit in range(2)]
        assert bins==([74304,7776],[38880,14688],[21600,32832])[count]
        even.append(F(bins[0],sum(bins)))
        n,raw=port_tables(law,old,t)
        fixed,tables=remove_forced(raw)
        roots,rows,_=eliminate_private(set(range(n))-fixed.keys(),tables)
        scalar,unary,binary=group_core(roots,rows)
        assert roots==list(range(4))
        allowed=[]
        for frame in product((0,1),repeat=4):
            try:
                w,edges=scaled_tables(unary,binary,frame)
            except ValueError:
                continue
            assert all(min(a,b,c)>0 and a>=2*max(b,c) and 0<=d<=min(b,c) for u,v,(a,b,c,d) in edges)
            totals=[0,0]
            for x in product((0,1),repeat=4):
                z=scalar
                for i,tbl in w.items():
                    z*=tbl[x[i]]
                for u,v,tbl in edges:
                    z*=tbl[2*x[u]+x[v]]
                totals[x[0]^frame[0]]+=z
            assert totals==bins
            allowed.append((frame,tuple(v/u for u,v in w.values())))
        assert len(allowed)==1 and allowed[0][0]==(0,0,0,0)
        assert allowed[0][1][0]==4**count
        if count<2:
            ScaledShore(law,old,t)
        else:
            refused("activity outside [0,4]",ScaledShore,law,old,t)
        print("reversals, bins, even, minimal activities",count,bins,even[-1],list(map(str,allowed[0][1])))
    # Even the coarse hot bound 2^N q <= 1 suffices, since every ground has the same naming count.
    assert even[0]-even[2]-F(1,82080)-F(1,54432)>F(1,2)
    print("gap, excess over half after both hot allowances",even[0]-even[2],
          even[0]-even[2]-F(1,2)-F(1,82080)-F(1,54432))


if __name__=="__main__":
    run()
