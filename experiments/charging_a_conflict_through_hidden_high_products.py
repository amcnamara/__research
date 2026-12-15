"""Use only measured parity clauses and the current pins.

cube() has the weaker promise, at most one deletion per hidden whole
pair. The guarantee for pinned() uses one deletion per full summand.
No rank computation or knowledge of the summands is needed at run time.
"""
from collections import Counter

from bisecting_the_residual_implications_of_hidden_parity_gates import up
from coupled_parity_selectors_on_an_activated_cubic_list import solve
from one_rank_dimension_on_graphic_parity_names import raw
from reading_triangle_components_before_a_physical_pin import observe, value
from check_binary_phases_and_shared_passive_inputs import closure


class Conflict:
    def __init__(self,n,H):
        self.n=n
        self.H=tuple(H)
        self.arms=raw.links(n,self.H)
        if self.arms is None:
            raise ValueError('the measured list must be paired')

    def cube(self):
        rows=[]
        for i,(a,b) in self.arms.items():
            if a and b:
                rows.extend(a+b)
            else:
                rows.append(2*i+int(bool(a)))
        w=solve(self.n,rows)
        if w is None:
            return 'OPEN',None
        assert all(w&m!=c for m,c in self.H)
        return 'YES',w

    def node(self,f,v):
        """Return verdict or the entire split class, after propagation."""
        state=up(self.H,f,v)
        if state is None:
            return 'NO',None,f,v
        f,v=state
        edge={}
        units=[]
        for i,arms in self.arms.items():
            if not f&i:
                for b,forms in enumerate(arms):
                    if forms:
                        units.append((i,1-b))
            else:
                for q in arms[int(bool(v&i))]:
                    if q>>1&f:
                        assert (q>>1)&~f==0
                        continue
                    a,b=[1<<j for j in raw.bits(q>>1)]
                    edge.setdefault(a,[]).append((b,q&1))
                    edge.setdefault(b,[]).append((a,q&1))
        label={}
        shift={}
        blocks={}
        for index in range(self.n):
            i=1<<index
            if f&i or i in label:
                continue
            shift[i]=0
            label[i]=i
            layer=[i]
            for a in layer:
                for b,t in edge.get(a,()):
                    s=shift[a]^t
                    if b in label:
                        if s!=shift[b]:
                            return 'NO',None,f,v
                    else:
                        shift[b]=s
                        label[b]=i
                        layer.append(b)
            blocks[i]=sum(layer)
        defaults={}
        conflict=set()
        for i,b in units:
            j=label[i]
            if defaults.setdefault(j,b^shift[i])!=b^shift[i]:
                conflict.add(blocks[j])
        if conflict:
            # Any choice works under the one-per-summand promise.
            return 'SPLIT',min(conflict,key=lambda g:g&-g),f,v
        w=v|sum(i for i,r in label.items() if defaults.get(r,0)^shift[i])
        assert w&f==v and all(w&m!=c for m,c in self.H)
        return 'YES',w,f,v

    def pinned(self,k,f=0,v=0,*,log=None,check=None):
        if k<0 or f<0 or f>>self.n or v&~f:
            raise ValueError('bad budget or pins')
        stack=[(f,v,0)]
        stats=Counter()
        limited=False
        while stack:
            a,b,h=stack.pop()
            kind,what,a,b=self.node(a,b)
            stats[kind]+=1
            stats['depth']=max(stats['depth'],h)
            if kind=='YES':
                if log is not None:
                    log.update(stats)
                return kind,what
            if kind=='NO':
                continue
            if check is not None:
                check(a,b,what)
            if h>=k:
                limited=True
                continue
            i=what&-what
            assert i and not a&i
            stack.extend(((a|i,b|i,h+1),(a|i,b,h+1)))
        if log is not None:
            log.update(stats)
        return ('OPEN' if limited else 'NO'),None


def public(N,rows):
    """Unpinned, no cost specified. Never exclude from the cube test."""
    for view in raw.presentations(raw.recover(N,rows)):
        try:
            job=Conflict(view.chart.n,raw.corner_list(view))
        except ValueError:
            continue
        answer,y=job.cube()
        if answer=='YES':
            x=view.lift(y)
            assert not raw.values(rows,raw.point(N,x))
            return answer,x
    return 'OPEN',None


def input_names(N,rows):
    """Recover also the common physical masking name for the pin interface."""
    obs=observe(N,rows)
    a=obs.a
    star=[divmod(t,N+1) for t, in (row for row in rows if len(row)==1) if t>N]
    (r,)=tuple(i+j-a for i,j in star if a in (i,j))
    counts=Counter(i+j-r for row in rows for t in row if t>N
                   for i,j in [divmod(t,N+1)] if r in (i,j))
    t=counts.most_common(1)[0][0]
    assert t not in obs.masks
    n=len(obs.variables)
    return obs,t,Conflict(n,sorted(closure(n,obs.H)[0]))


def sparse(N,rows,pins,k,*,log=None):
    """Literal old-name prices with the physical masking bit pinned to zero.

    pins is a dictionary on the old wire IDs and the mask. The extra zero
    is required also on negative trials. No pin is applied to other slack.
    """
    obs,t,job=input_names(N,rows)
    pins=dict(pins)
    if pins.pop(t,None)!=0:
        raise ValueError('the physical zero mask pin is required')
    if not set(pins)<=set(obs.variables) or any(b not in (0,1) for b in pins.values()):
        raise ValueError('need Boolean pins on the physical old names')
    f=sum(obs.masks[j] for j in pins)
    v=sum(obs.masks[j] for j,b in pins.items() if b)
    ans,w=job.pinned(k,f,v,log=log)
    if w is None:
        return ans,None
    x=obs.lift(w)
    assert x[t]==0 and all(x[j]==b for j,b in pins.items())
    assert not any(value(N,x,r) for r in rows)
    return ans,x
