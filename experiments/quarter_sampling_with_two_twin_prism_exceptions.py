"""True twins of arbitrary degree merge to weight two at the marked edge."""
from dataclasses import replace
from fractions import Fraction as F
from sys import argv

from delaying_shared_neighbors_of_a_remote_prism_exception import (
    DEPTH,GRID,ReceivedJoin,RotationFactors,active_graph,marker_bounds,
    local,widths,estimate as single,
)


def coalesce(w,a,ports):
    if len(ports)!=2 or any(w[i]!=1 or len(a[i])>6 for i in ports):
        raise ValueError("need two ordinary unit endpoints")
    hubs = [v for v in a if w[v]==1 and len(a[v])>6]
    if len(hubs)!=2:
        raise ValueError("need two exceptional units")
    u,v = hubs
    if (a[u]-{v})!=(a[v]-{u}) or set(ports)&a[u]:
        raise ValueError("different or nonremote twin neighborhoods")
    mult = 2 if v in a[u] else 3
    adj = {i:row-{v} for i,row in a.items() if i!=v}
    assert all(len(adj[t])<=5 for t in adj[u] if w[t]==1)
    merged = {i:w[i] for i in adj}
    # local receives the multiplier explicitly, including at height zero.
    return merged,adj,u,mult


def estimate(rec):
    base = marker_bounds(rec.triples,rec.marker)
    coin = base.coin(rec)
    if coin.error<F(1,4):
        return coin,-1,0
    if base.kind!="00" or not all(base.activity):
        raise ValueError("expected both-absent marker")
    f = RotationFactors(rec.triples,rec.marker)
    w,a = active_graph(f)
    ports,_ = f.tables[f.at]
    if sum(w[i]==1 and len(a[i])>6 for i in a)<2:
        return single(rec)
    w,a,z,mult = coalesce(w,a,ports)
    low,high = base.refined
    calls = 0
    for h in range(DEPTH+1):
        (l,u),n = local(w,a,ports,z,h,multiplicity=mult)
        calls += n
        low,high = max(l,low),min(u,high)
        if high<low:
            raise ArithmeticError("inconsistent price")
        coin = replace(base,refined=(low,high)).coin(rec)
        if coin.error<F(1,4):
            return coin,h,calls
    if mult==3:
        raise ValueError("unresolved independent twins")
    raise ArithmeticError("adjacent twin bound exceeded")


def sample(reader,pins,obs,tap,rng):
    return estimate(ReceivedJoin(reader,pins,obs,tap))[0].draw(rng)


def check():
    from check_measured_unit_pairs_behind_a_remote_prism_exception import all_counts,model
    from check_two_remote_unit_sites_on_measured_prism_bundles import fixture
    from two_remote_switches_at_a_numbered_prism_pair import Arms
    for m in (2,3):
        all_counts(m)
        for inv in (False,True):
            p,table = fixture(Arms(12,twins=True,adjacent=(m==2)),inv)
            rec = model(p)
            weights = tuple(map(sum,zip(*table)))
            assert all(table[i]==table[1] for i in range(1,m+1))
            truth = F(weights[1-inv],sum(weights))
            old = marker_bounds(rec.triples,rec.marker).coin(rec)
            assert abs(truth-old.probability())>F(1,4)
            coin,h,calls = estimate(rec)
            assert abs(truth-coin.probability())<=coin.error<F(1,4)
            print("multiplicity,sign,truth,old miss,bound,height,calls",m,inv,truth,
                  float(abs(truth-old.probability())),float(coin.error),h,calls)
    # The single-exception cut does not apply after coalescing independent
    # twins. Use seven contacts. On deleting the first, each of the
    # remaining six has three unit children with private 1/8 leaves.
    d = 1/(1+F(9,17)**3)
    assert 3*d**6>1


def envelope(m):
    w = widths(multiplicity=m)
    assert len(w)==56
    opt = max(w,key=w.get)
    bound = w[opt]+F(24*(5**(DEPTH+1)-1),4*GRID)
    print("multiplicity,case,width,rounded",m,opt,w[opt],float(bound))
    if m==2:
        assert bound<F(49721,100000)
    else:
        assert w[opt]>F(51,100)


if __name__=="__main__":
    if len(argv)>1:
        envelope(int(argv[1]))
    else:
        check()
