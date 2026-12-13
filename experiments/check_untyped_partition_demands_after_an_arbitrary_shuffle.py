"""Finite anonymous inputs. No ordered supports, rows, atom blocks or positive labels."""
from array import array
from itertools import combinations, product
from random import Random
from types import SimpleNamespace

from shared_demand_sites_in_two_cubic_charge_graphs import Demands
from two_injections_for_growing_cubic_charge_demands import Injections


def observations(p,seed=276373):
    """Return affine columns and a shuffled subset of product zeros."""
    rng = Random(seed)
    perm = array("I",range(p.L))
    rng.shuffle(perm)
    assert p.L < 1<<32

    # First retain global singles and pairs. Hide their coordinates by a
    # sparse invertible shear, translation and permutation. Zero indexes 1.
    supports = [tuple(sorted(map(abs,row))) for row in p.rows]
    keys = list(range(1,p.n+1))+sorted({t for s in supports for t in combinations(s,2)})
    axis = list(range(1,len(keys)+1))
    rng.shuffle(axis)
    rng.shuffle(keys)
    basis = {}
    for i,name in enumerate(keys):
        variables = set(axis[max(0,i-1):i+1])
        if rng.getrandbits(1):
            variables.add(0)
        basis[name] = variables

    one = {0}
    columns = [None]*p.L
    zeros = array("Q")
    for j in range(1,p.n+1):
        columns[perm[2*j-1]] = tuple(sorted(basis[j]))
        columns[perm[2*j-2]] = tuple(sorted(basis[j]^one))
    for i,((x,y,z),row) in enumerate(zip(supports,p.rows,strict=True)):
        a,b,c = basis[x],basis[y],basis[z]
        ab,ac,bc = basis[x,y],basis[x,z],basis[y,z]
        # Lower terms of (x or 1+x)*(y or 1+y)*(z or 1+z) in product order.
        low = (one^a^b^c^ab^ac^bc,c^ac^bc,b^ab^bc,bc,a^ab^ac,ac,ab,set())
        miss = 4*(-x in row)+2*(-y in row)+(-z in row)
        for mask in range(8):
            if mask==miss:
                continue
            r = perm[2*p.n+7*i+mask-int(mask>miss)]
            columns[r] = tuple(sorted(low[mask]^low[miss]))
            for j,t in enumerate((x,y,z)):
                l = perm[2*t-1-((mask>>(2-j))&1)]
                zeros.append((r<<32)|l if rng.getrandbits(1) else (l<<32)|r)
    rng.shuffle(zeros)
    return (columns,zeros,tuple(sorted(basis[2]))),perm


def original(rows,perm):
    return {tuple(sorted(perm[2*abs(i)-2+int(i<0)] for i in row)) for row in rows}


def overlaps():
    from numbered_affine_partitions_of_demands import group,exclusions
    corners = tuple(product(range(2),repeat=3))
    count = 0
    for mask in range(1,256):
        rows = [tuple((j+1)*(-1 if bit else 1) for j,bit in enumerate(v))
                for k,v in enumerate(corners) if mask>>k&1]
        if mask%2:
            rows.append(rows[-1])
        packet,perm = observations(SimpleNamespace(n=3,L=6+7*len(rows),rows=rows),439+mask)
        _,opp,_,found = group(*packet)
        assert exclusions(found,opp)==original(rows,perm)
        count += len(rows)
    print("repeated triples",255,"clause copies",count)


def test(p,seed=276373):
    from numbered_affine_partitions_of_demands import compare
    packet,perm = observations(p,seed)
    print("packet",p.L,len(packet[1]),p.k,seed,flush=True)
    cases,miss,variables,groups_count = compare(*packet)
    # The original correspondence is opened only after both calls.
    assert miss==original(p.rows,perm) and variables==p.n
    print("recovered variables, scopes, exclusions",variables,groups_count,len(miss),flush=True)
    for bit,result in enumerate(cases):
        ids,groups,fields,values,bounds,joint,stats = result
        at = {v:j for j,v in enumerate(perm[:2*p.n])}
        old = []
        for a,b in groups:
            u, = [at[i] for i in a if i in at]
            v, = [at[i] for i in b if i in at]
            assert u^v==1
            old.append((u//2+1,u%2))
        assert sorted(i for i,_ in old)==list(range(6,p.last))
        flip = old[0][1]==0
        for q,(signs,r) in fields.items():
            assert signs==tuple(1 if bit==old[0][1] else -1 for _,bit in old)
            assert r==(len(ids)+bit+p.k if flip else -bit-p.k)%q
        k = getattr(p,"size",0)
        assert bounds==(k,len(ids)-k)
        assert bool(joint)==(p.k==bit or len(ids)==14)
        if p.k!=bit and len(ids)==14:
            assert joint==[0 if flip else 14]
        print("trial",bit,len(ids),ids[:3],sum(i not in at for i in ids),
              fields[3][0].count(-1),values,bounds,joint,stats,flush=True)


if __name__=="__main__":
    overlaps()
    for s in range(2):
        for p in (Demands(s),Demands(s,spread=14),Injections(s)):
            test(p)
