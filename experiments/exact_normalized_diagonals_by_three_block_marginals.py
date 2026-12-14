"""Eliminate each three-block normalized binary table separately.

Diagnostic for small visible pieces. No block or clause identities will
reach the downstream reader of the resulting affine columns.
"""
from itertools import combinations
from functools import cache
from check_protected_offsets_by_full_binary_prism_tensors import gate_space


@cache
def pattern(n,m,p,a,b,c):
    """Eliminate compatible cells, retaining all equations on pair marginals."""
    xy=[(i,j) for i in range(n) for j in range(m) if a>>(i*m+j)&1]
    xz=[(i,k) for i in range(n) for k in range(p) if b>>(i*p+k)&1]
    yz=[(j,k) for j in range(m) for k in range(p) if c>>(j*p+k)&1]
    off=len(xy)+len(xz)
    mu=[1<<i for i in range(off+len(yz))]
    e={k:i+len(xy) for i,k in enumerate(xz)}
    f={k:i+off for i,k in enumerate(yz)}
    ptr=len(mu)
    for r,(i,j) in enumerate(xy):
        for k in range(p):
            if (i,k) not in e or (j,k) not in f:continue
            mu[r]|=1<<ptr
            mu[e[i,k]]|=1<<ptr
            mu[f[j,k]]|=1<<ptr
            ptr+=1
    piv={}
    out=[]
    for v in mu:
        while v.bit_length()>len(mu):
            r=v.bit_length()
            if r not in piv:
                piv[r]=v
                v=0
                break
            v ^= piv[r]
        if v:
            out.append(tuple(i for i in range(len(mu)) if v>>i&1))
    return out


def marginals(rows, *, serve=None):
    groups,deny=gate_space(rows)
    n=sum(map(len,groups))
    hi={}
    def ins(v):
        while v:
            k=max(v)
            if k not in hi:
                hi[k]=v
                return
            v^=hi[k]
    pair={}
    for g in groups:
        ins({i+1 for i in g}|{0})
    for i,j in combinations(range(len(groups)),2):
        a,b=groups[i],groups[j]
        mat=tuple((x,y) for x in a for y in b if not deny(x,y))
        keys=tuple((x+1)*n+(y+1)+n for x,y in mat)
        for x in a:ins({x+1}|{k for k,(u,v) in zip(keys,mat) if x==u})
        for y in b:ins({y+1}|{k for k,(u,v) in zip(keys,mat) if y==v})
        mask=sum(1<<((x-a[0])*len(b)+y-b[0]) for x,y in mat)
        pair[i,j]=(mask,keys)

    for i,j,k in combinations(range(len(groups)),3):
        a,x=pair[i,j]
        b,y=pair[i,k]
        c,z=pair[j,k]
        rules=pattern(len(groups[i]),len(groups[j]),len(groups[k]),a,b,c)
        items=x+y+z
        for rule in rules:ins({items[t] for t in rule})

    f={}
    for i in range(n+1):
        if i not in hi:f[i]=1<<i
        else:
            f[i]=0
            for k in hi[i]-{i}: f[i]^=f[k]
    assert 0 not in hi, "empty normalized space"
    ds = [f[i+1] for i in range(n)]
    if serve is None:
        return ds

    # The caller gets only scalar forms and M_ij in common coordinates.
    # Incompatible pairs were omitted and therefore have value zero.
    free = n+1
    for i in sorted(i for _,keys in pair.values() for i in keys):
        if i not in hi:
            f[i] = 1<<free
            free += 1
        else:
            f[i] = 0
            for k in hi[i]-{i}:
                f[i] ^= f[k]
    def cell(x,y):
        if x==y:
            return ds[x]
        x,y = sorted((x,y))
        return f.get((x+1)*n+(y+1)+n,0)
    return serve(ds,cell)


def shift(q,k=None):
    assert q in (3,5) and k in (None,0,1)
    a=list(range(2,2+q))
    b=list(range(2+q,2+2*q))
    h=2+2*q
    rows=[(1,-a[j],b[j]) for j in range(q)]+[(-1,-a[j],b[j-1]) for j in range(q)]
    pad=[tuple(-(h+i) if m>>i&1 else h+i for i in range(3)) for m in range(1,8)]

    z=h+3
    for group in (a,b):
        rows.extend((-x,-y,h) for x,y in combinations(group,2))
        if q==3:
            rows.append(tuple(group))
        else:
            x=group[0]
            for y in group[1:-1]:
                rows.extend([(x,y,-z),(-x,z,h),(-y,z,h),(-x,-y,h)])
                x=z
                z+=1
            rows.extend([(x,group[-1],h),(-x,-group[-1],h)])
    if k is not None: rows.append((1 if k else -1,h,h+1))
    return rows+pad
