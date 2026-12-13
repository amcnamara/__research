"""Realize the blind-weight examples as a growing family on signed triples."""
from check_centroid_factors_of_refactored_sat_joins import Print, legal
from check_rank_two_weights_of_measured_four_element_products import gate
from linear_couplings_of_hidden_quadratic_sat_factors import CoupledJoin
from semilinear_shift_grouping import solver
from terminal_pfaffian_minors import mul


def chain(types):
    n=2*len(types)+1
    words=range(1,4*n+1)
    p=Print(words)
    p.begin()
    def image(z):
        result=0
        seed=1
        for i,k in enumerate(types):
            output,seed=gate(k,seed,(z>>(8*i))&255)
            result |= output<<(4*i)
        a=z>>(8*len(types))
        last=mul(a&3,a>>2)^((a>>2)&2)^2^(3*seed)
        return result | (last<<(4*len(types)))
    c=image(0)
    L=[image(1<<i)^c for i in range(4*n)]
    for i in range(n):
        a,b,f,h=(4*i+j for j in range(1,5))
        u,v,w,t=p.mul(a,f),p.mul(b,h),p.mul(a,h),p.mul(b,f)
        for j,outputs in enumerate(([u,v],[w,t,v]),start=2*i):
            p.parity(outputs+[x for x,y in enumerate(L,1) if y>>j&1],c>>j&1)
    return CoupledJoin(tuple(words),p.blocks),p.blocks[0],image


def small():
    widths=[]
    for k in range(12):
        join,rows,image=chain((k,))
        assert join.ranks==(2,2,2)
        widths.append(join.width)
        accepted={z for z in range(4096) if not image(z)}
        assert join.count()==len(accepted)
        stats=[0,0]
        for j in range(join.count()):
            w=join.unrank(j)
            assert legal(rows,w)
            z=sum(w[i]<<(i-1) for i in range(1,13))
            accepted.remove(z)
            stats[w[9]]+=1
        assert not accepted and stats[0] and stats[1]==(28 if k<10 else 16)
        print("kind",k,"clauses",len(rows),"width",join.width,"both pin counts",stats)
    print("largest width",max(widths))


def growing(types):
    # A witness from the local truth tables without looking at any proposed weights.
    join,rows,image=chain(types)
    z=sum(next(x for x in range(256) if gate(k,1,x)==(0,1))<<(8*i)
          for i,k in enumerate(types)) | (5<<(8*len(types)))
    assert not image(z)
    assert not join.core.radical_steps
    inverse,_=solver(join.core.basis)
    reduced=inverse(z^join.core.origin)
    w=join._restore(reduced,0)
    assert legal(rows,w) and w[8*len(types)+1]
    print("modules",len(types),"sites",len(join.ranks),"width",join.width,
          "triples",len(rows),"complete Boolean names",len(w))


if __name__=="__main__":
    small()
    growing(tuple(range(12)))
