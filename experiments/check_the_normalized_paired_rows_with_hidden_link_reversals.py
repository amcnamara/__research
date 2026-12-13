from itertools import product
from types import SimpleNamespace
from check_the_conflicts_of_paired_demand_rows import Paired
from check_both_charges_after_every_conflict_pair_is_erased import restricted
from reading_both_charges_from_normalized_diagonals_alone import received
from paired_token_banks_from_the_normalized_diagonal_alone import paired_received


def connected_inputs(p):
    """Concatenate the actual component charts before the anonymous shuffle."""
    w=SimpleNamespace(k=p.k,last=p.last,L=p.L,rows=p.rows,n=p.n,
        frees=[[(d,None) for d in p.free]],
        edge_bits={t:list(z.values()) for t,z in p.leaves.items()},
        prefix_bits=p.prefixes,real={},shift={},prefix={},pin={},inc={},edges=[])
    for (j,q),(source,names,_,_,_) in p.parts.items():
        def edge(e):return tuple((j,v) for v in e)
        def tags(g):return tuple(names[x] for x in g)
        if q==3:
            w.edges.extend(edge(e) for e in source.edges)
            w.inc.update({(j,v):[edge(e) for e in es] for v,es in source.inc.items()})
            w.pin.update({(j,v):names[c] for v,c in source.pin.items()})
        else:
            assert all(w.pin[j,v]==names[c] for v,c in source.pin.items())
        for e in source.edges:
            w.real[q,edge(e)]=tags(source.real[q,e])
            if (q,e) in source.shift:
                w.shift[q,edge(e)]=tags(source.shift[q,e])
        if q==5:
            w.prefix.update({(tags(g),i):names[x] for (g,i),x in source.prefix.items()})
    return w


def true_label(p,word,old):
    """Numbered literal or lexicographic seven-record label, before the shuffle."""
    if old<2*p.n:
        return int(word[old//2+1]==old%2)
    r,j=divmod(old-2*p.n,7)
    row=p.rows[r]
    miss=tuple(int(i<0) for i in row)
    bits=[a for a in product(range(2),repeat=3) if a!=miss][j]
    return int(tuple(word[abs(i)] for i in row)==bits)


def extremes(p,names,terms,leaves,old,order,answer):
    raw=[]
    totals=[]
    for t in (0,30):
        y=[int(i<j) for g,j in zip(p.sites,[15+13*p.k,30-t,t],strict=True)
           for i in range(len(g))]
        pos=p.assign(y)
        assert p.score(p.k,y,pos)==[]
        word=p.decorate(p.k,y,pos)
        count=sum(true_label(p,word,names[j])==b for j,b in terms)
        assert [count]==answer[p.k][2]
        for name,(r,i,s) in leaves.items():
            assert true_label(p,word,names[name])==int(pos[old[r]]==order[i][0]-6)
        raw.append(sum(word[j] for j in range(6,p.last)))
        totals.append(count)
    assert raw==[75+13*p.k,15+13*p.k]
    print('literal words, clauses each',len(p.rows),'raw',raw,'reported',totals,
          'record terms',sum(names[j]>=2*p.n for j,_ in terms),flush=True)


def check(kappa,reverse=2,seed=772011):
    p=Paired(kappa,3,reverse=reverse)
    forms,mark,names,x=restricted(connected_inputs(p),seed)
    print('labels',len(forms),'distinct',len(set(forms)),'kappa',kappa,'reverse',reverse,flush=True)
    try:
        received(forms,mark)
    except AssertionError:
        pass
    else:
        raise AssertionError('complete-list reader did not decline')
    got,terms,h,leaves,local,remote,answer=paired_received(forms,mark)
    print('terms',terms[:4],'banks',sum(h),'leaves',len(leaves),
          'local',len(local),'partner',len(remote),'trials',answer,flush=True)
    assert got==kappa
    target={x[i]^b:(i,b) for i in range(6,p.last) for b in (0,1)}
    ordering=[target[forms[j]] for j,b in terms]
    assert sorted(i for i,_ in ordering)==list(range(6,p.last))
    assert all(a==int(i in p.reversed_sites) for a,(i,_) in zip(h,ordering))
    reversed_count=ordering[0][1]^h[0]
    assert all(b==(1^u^v^reversed_count) for (_,b),(_,u),v in zip(terms,ordering,h))
    by_name={x[var]:(t,i) for t,row in p.leaves.items() for i,var in row.items()}
    old={}
    hit={}
    for name,(r,i,s) in leaves.items():
        t,j=by_name[forms[name]]
        assert j==ordering[i][0]-6 and t[1]==s
        assert old.setdefault(r,t)==t
        hit[t,j]=name
    assert set(old.values())==set(p.leaves) and len(hit)==len(by_name)
    def pair(a,b):
        return tuple(sorted([hit[a],hit[b]]))
    assert local=={pair((a,i),(b,i)) for i,a,b in p.exclusions}
    assert remote=={pair(((g,1,j),i),((g,0,j),p.shift[i])) for g,j,i in p.remote}
    for trial,(b,residue,kept) in answer.items():
        assert b==trial
        v=p.nsites+kappa+b if reversed_count else -kappa-b
        assert (v%3,v%5)==residue and (bool(kept)==(trial==kappa))
    print('all labels verified, complement',reversed_count,flush=True)
    extremes(p,names,terms,leaves,old,ordering,answer)


if __name__=='__main__':
    check(0)
    check(1)
