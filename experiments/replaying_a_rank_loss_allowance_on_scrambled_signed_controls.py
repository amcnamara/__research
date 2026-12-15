"""No supplied partition. Compare signed prototypes after a new physical scrambling."""
from itertools import combinations
from obtaining_exact_parity_parts_at_one_lost_dimension import recover,labels,union
from checking_recovered_parts_by_enumerating_their_total_loss import corners
from check_parity_parts_on_a_ring_of_triangles import locks, emit, observe, closure
from recovering_a_low_loss_partition_of_parity_products import Recovered


def evaluate(n,gate):
    # Weight at most two determines every quadratic Boolean function.
    pts = [0]+[1<<i for i in range(n)]+[(1<<i)|(1<<j) for i,j in combinations(range(n),2)]
    i,b,u,v,e = gate
    def bad(x):
        return int(bool(x&i)==b and bool(x&u)^bool(x&v)^e)
    return sum(bad(x)<<j for j,x in enumerate(pts))


def row_rank(columns):
    # Eliminate on rows of the evaluation matrix, rather than product columns.
    basis = {}
    for i in range(max(x.bit_length() for x in columns)):
        x = sum(((v>>i)&1)<<j for j,v in enumerate(columns))
        while x:
            k = x & -x
            if k not in basis:
                basis[k] = x
                break
            x ^= basis[k]
    return len(basis)


def charge(gates,n,d):
    vals = [evaluate(n,g) for g in gates]
    L = [labels(g) for g in gates]
    r = row_rank(vals)
    exact,method = recover(vals,L,d)
    assert sorted(j for C in exact for j in C)==list(range(len(vals)))
    D = max(len(union(L,C)) for C in exact)
    t = sum(row_rank([vals[i] for i in C]) for C in exact)-r
    assert D<=d and t<=1
    return r,t,D,method,exact


def check(m,r,sign):
    base,deleted,H,F = locks(m,sign,r=r)
    N,rows,ids,_ = emit(base.n,F,2,9162)
    ob = observe(N,rows)
    measured = sorted(closure(base.n,ob.H)[0],reverse=True)
    job = Recovered(base.n,measured,4,1)
    move = {1<<i:1<<ob.variables.index(p) for i,p in enumerate(ids)}
    def remap(x):
        return sum(j for i,j in move.items() if x&i)
    assert sorted((remap(m),remap(v)) for m,v in H)==sorted(measured)
    sets = list(job.gates.values())
    G = [g for part in sets for g in part]
    assert sorted(p for g in G for p in corners(g))==sorted(measured)
    rank,t,width,method,exact = charge(G,base.n,4)
    assert rank==job.plan.rank
    assert sum(row_rank([evaluate(base.n,g) for g in part]) for part in sets)-rank==job.deficit
    assert job.d==max(len(set().union(*(labels(g) for g in part))) for part in sets)
    stats = {}
    verdict,w = job.trial(6+job.deficit,stats)
    assert verdict == ("YES" if sign else "NO")
    first_d = job.d
    job.gates = {j:[G[i] for i in C] for j,C in enumerate(exact)}
    job.d,job.deficit = width,t
    job.blocks = {j:0 for j in job.gates}
    for j,part in job.gates.items():
        for i,_,u,v,_ in part:
            job.blocks[j] |= i|u|v
    newlog = {}
    again,new = job.trial(6+t,newlog)
    assert again==verdict
    for x in ([w,new] if sign else []):
        lifted = ob.lift(x)
        z = sum(lifted[i]<<j for j,i in enumerate(ids))
        assert all(z&s != b for s,b in H)
        def point(i):
            if i==0:
                return 1
            if i<=N:
                return lifted[i]
            u,v = divmod(i,N+1)
            return lifted[u]*lifted[v]
        assert all(sum(point(i) for i in row)%2==0 for row in rows)
    print("printed",m,r,sign,N,len(rows),first_d,job.plan.long,
          job.plan.long_rank,job.plan.loss,stats["steps"],verdict,"exact",rank,t,width,method,newlog["steps"])


if __name__ == "__main__":
    for sign in (False,True):
        check(0,3,sign)
        check(1,10,sign)
