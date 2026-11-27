"""Exact linear synthesis and component-wise phase construction on binary syndromes."""
from collections import deque
from itertools import product
from random import Random


def dot(a,b):
    return (a&b).bit_count()%2


def solve(rows):
    piv={}
    for u,v in rows:
        while u:
            j=u.bit_length()-1
            if j not in piv:
                piv[j]=(u,v)
                break
            a,b=piv[j]
            u,v=u^a,v^b
        if not u and v:
            return None
    x=0
    for j,(u,v) in sorted(piv.items()):
        x|=(dot(x,u)^v)<<j
    return x


def quotient(k,rows):
    nq=1<<k
    graph=[[] for _ in range(nq)]
    for b,v,window in rows:
        for q in range(nq):
            if q not in window:
                z=q^(b%(1<<k))
                graph[q].append((z,b>>k,v))
                graph[z].append((q,b>>k,v))
    out={}
    for root in range(nq):
        if root in out:
            continue
        info={root:(0,0)}
        queue=deque([root])
        checks=[]
        while queue:
            q=queue.popleft()
            h,t=info[q]
            for z,u,v in graph[q]:
                if z not in info:
                    info[z]=(h^u,t^v)
                    queue.append(z)
                ph,pt=info[z]
                checks.append((ph^h^u,pt^t^v))
        a=solve(checks)
        if a is None:
            return None
        out.update({q:(a,t^dot(a,h)) for q,(h,t) in info.items()})
    return out


def compare():
    rng=Random(517)
    yes=no=labels=0
    for trial in range(360):
        r,k=4,trial%4
        mask=(1<<k)-1
        rows=[(rng.randrange(1,1<<r),rng.randrange(2),
               {q for q in range(1<<k) if rng.random()<.45}) for _ in range(8)]
        direct=solve(((1<<s)^(1<<(s^b)),v) for b,v,W in rows
                     for s in range(1<<r) if s&mask not in W)
        record=quotient(k,rows)
        assert (direct is None)==(record is None)
        if direct is None:
            no+=1
            continue
        yes+=1
        f=[dot(record[s&mask][0],s>>k)^record[s&mask][1] for s in range(1<<r)]
        score=0
        for b,v,W in rows:
            for s in range(1<<r):
                err=f[s]^f[s^b]^v
                assert not err or s&mask in W
                score+=err
        candidates={a<<k|q for a,_ in record.values() for q in range(1<<k)}
        for w in range(1<<r):
            amp=sum((-1)**(bit^dot(w,s)) for s,bit in enumerate(f))
            assert not amp or w in candidates
        assert min(sum(dot(w,b)^v for b,v,_ in rows) for w in candidates)*(1<<r)<=score
        labels+=len(candidates)
    assert yes and no
    return yes,no,labels


def cubic_fixture():
    # In binary coordinates, four protected columns form a circuit. The last
    # two coordinates of a spanning basis can be supplied by unprotected rows.
    protected=[(3,0),(10,0),(23,0),(30,1)]
    assert solve(protected) is None
    original=[3,7,9,14,19,20,26]
    mons=[m for m in range(32) if m.bit_count()<=3]
    def monomial_row(x):
        return sum(1<<j for j,m in enumerate(mons) if m&x==m)
    def value(x):
        return sum(m&x==m for m in original)%2
    windows=[]
    for b,v in protected:
        bad={x for x in range(32) if value(x)^value(x^b)^v}
        assert len(bad)==8
        # Extract two parity checks for the affine error plane from the fixture.
        equations=[(l,dot(l,min(bad))) for l in range(1,32)
                   if all(dot(l,z)==dot(l,min(bad)) for z in bad)]
        assert len(equations)==3
        windows.append(equations[:2])
    rows=[]
    for (b,v),W in zip(protected,windows):
        for s in range(32):
            if any(dot(l,s)!=c for l,c in W):
                rows.append((monomial_row(s)^monomial_row(s^b),v))
    f=solve(rows)
    assert f is not None
    for b,v in protected:
        count=sum(dot(f,monomial_row(s)^monomial_row(s^b))^v for s in range(32))
        assert count in (0,8)
    return len(rows)


if __name__ == "__main__":
    print("quotient phases (feasible, inconsistent, tested words):",compare())
    print("cubic synthesis constraints on inconsistent protected signs:",cubic_fixture())
