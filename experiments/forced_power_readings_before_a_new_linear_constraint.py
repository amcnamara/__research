"""Exact finite controls for charging force to a new affine restriction."""
from fractions import Fraction as F
from itertools import product

from the_empty_half_of_a_committed_affine_graph import (
    affine_path, all_charges, bank, bias, parity,
)
from coded_affine_filters_on_whole_hybrid_graphs import rank
from one_activation_body_for_all_hashes_and_parity_masks import Alphabet, HashBody
from naming_a_multiparty_dnf_term_in_public_clause_activations import public_rows, verify


def graph(d,rows):
    return [u+sum((parity(u&a) ^ (j&1)) << (d+j) for j,a in enumerate(rows))
            for u in range(1<<d)]


def mask_prob(T,tags):
    if not T:
        return F()
    return F(2,1<<rank(x for j,x in enumerate(tags) if T>>j&1))


def exhaust(d,rows):
    n=d+len(rows)
    A=Alphabet(n)
    W=graph(d,rows)
    tags=[A.tag(x,n.bit_length()**2-1) for x in W]
    e=bias(d,rows)
    count=1<<(1<<d)
    forced=[mask_prob(T,tags) for T in range(count)]
    plain=[mask_prob(T,[2*x+1 for x in W]) for T in range(count)]
    assert all(f<=g for f,g in zip(forced,plain,strict=True))
    totals=all_charges(d,rows,forced)
    affine=all_charges(d,rows,plain)
    exact=F(2)-F(1,1<<d)
    if not e:
        assert set(affine)=={0,exact} and max(totals)==exact
    assert max(affine)<=exact+2*d*e
    layers=affine_path(d,rows)
    for T in range(0,count,max(1,count//246)):
        direct=sum(p*forced[T&r] for layer in layers for r,p in layer.items())
        assert direct==totals[T]
    print("subsets",d,len(rows),count,"bias",e,"regions",
          [len(l) for l in layers],"maxima",max(totals),max(affine))
    if d!=3:
        return
    # At each actual state test every possible retained subset and compare
    # the proposed conditional loss to the corrected local expression.
    tests=naive=0
    worst=[]
    for j,layer in enumerate(layers[:-1]):
        deficit=F()
        p=F(1,1<<(d-j))
        for R in layer:
            available=[a for a in rows if len({parity(a&u) for u in range(1<<d)
                                                if R>>u&1})==2]
            T=R
            while T:
                u=(T&-T).bit_length()-1
                same=sum(all(not parity(a&(x^u)) for x in range(1<<d) if T>>x&1)
                         for a in available)
                loss2=F(same,len(available))
                deficit=max(deficit,forced[T]-loss2)
                tests+=1
                naive+=int(forced[T]>loss2)
                assert forced[T]<=p+(1-p)*loss2+2*e
                if not e:
                    assert plain[T]==p+(1-p)*loss2
                T=(T-1)&R
        worst.append(deficit)
    print("node tests, naive failures, maxima",tests,naive,worst)


def large():
    d=6
    rows=(1,2,4,8,16,32,63)
    W=graph(d,rows)
    n=d+len(rows)
    t=n.bit_length()**2-1
    tags=[Alphabet(n).tag(x,t) for x in W]
    h=rank(tags)
    print("above cutoff",len(tags),2*t,h,"raw rank",rank(2*x+1 for x in W))
    assert 2*t<h<len(tags)
    assert all(x&1 for x in tags)
    # The exact forcing probability can exceed the independent model.
    assert F(2,1<<len(W))<F(2,1<<h)<=F(1,1<<d)


def signed():
    d=3
    rows=tuple(range(7))
    W=graph(d,rows)
    n=d+len(rows)
    assert rank([3,5,6])==2 and rank([3,5,4])==3

    def enforce(mask,bit):
        # Parity pins of width at most three, using distinct existing variables.
        ids=[i for i in range(n) if mask>>i&1]
        assert 1<=len(ids)<=3
        ids+= [i for i in range(n) if i not in ids][:3-len(ids)]
        for bits in product((0,1),repeat=3):
            if sum(b*(mask>>i&1) for b,i in zip(bits,ids,strict=True))%2!=bit:
                yield tuple((-1)**b*(i+1) for i,b in zip(ids,bits,strict=True))

    graph_clauses=[row for j,a in enumerate(rows)
                   for row in enforce(a^(1<<(d+j)),j&1)]
    T={0,1,2,5}
    restrict=[tuple((-1)**(x>>i&1)*(i+1) for i in range(d)) for x in set(range(8))-T]
    # The designated slot is opposite the prescribed value. Replacing that
    # slot by NO amounts here to requiring the prescribed parity on u.
    picks=((3,1),(5,0),(4,1))
    checked=0
    for j in range(4):
        prefix=picks[:j]
        absent={(a,b^1) for a,b in prefix}
        known={(a,b):b^(i&1) for i,a in enumerate(rows) for b in (0,1)
               if (a,b) not in absent}
        assert len(known)==2*len(rows)-j
        R=[u for u in range(8) if all(parity(a&u)==b for a,b in prefix)]
        assert len(R)==1<<(d-j)
        for u in R:
            assert W[u]==u+sum(known[a,parity(a&u)]<<(d+i) for i,a in enumerate(rows))
        keep=[W[u] for u in R if u in T]
        clauses=graph_clauses+restrict+[row for a,b in prefix for row in enforce(a,b)]
        p=HashBody(n,clauses)
        assert set(keep)=={x for x in range(1<<n) if p.verified(x)}
        # Independent mask axes, with an exact uniform projected distribution.
        tags=[p.field.tag(x,p.t) for x in keep]
        axes=[]
        columns=[]
        for i in range(p.D):
            c=sum((e>>i&1)<<j for j,e in enumerate(tags))
            if rank(columns+[c])>len(columns):
                columns.append(c)
                axes.append(i)
        assert len(axes)==len(keep)
        stats=[0]*4
        core=public_rows(p,None,(0,)*p.prefix)[0][p.mark:]
        for w,z in product(range(1<<len(axes)),range(2)):
            h=sum((w>>i&1)<<c for i,c in enumerate(axes))
            history=p.history(0,4,[0]*(p.q-1),h,z)
            answers=0
            for x,code in zip(keep,tags,strict=True):
                bit=parity(h&code)^z
                answers|=1<<bit
                if w in (0,(1<<len(axes))-1):
                    for b in (0,1):
                        trial=tuple((i,1+v,1+v) for i,v in enumerate(history+(b,)))+core
                        ok=verify(p,history,b,trial,p.complete(history,b,[x]))
                        assert ok==(b==bit)
                        checked+=1
            stats[answers]+=1
        assert F(stats[1]+stats[2],sum(stats))==mask_prob((1<<len(tags))-1,tags)
        print("public",j,p.n,len(core),len(keep),stats)
    print("verified sign completions",checked)


if __name__=="__main__":
    for d,rows in ((3,tuple(range(8))),(3,tuple(range(7))),
                   (4,tuple(range(16))),(4,tuple(range(16))+(1,1,0))):
        exhaust(d,rows)
    large()
    for d,J in ((3,3),(6,4),(10,4)):
        h,R=bank(d,J)
        b=bias(d,R)
        assert rank(R)==d and b<=F(2,J)
        print("concatenation",d,J,h,len(R),len(set(R)),b)
    signed()
