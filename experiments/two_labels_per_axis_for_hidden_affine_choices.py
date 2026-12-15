"""A small public bank supporting products of pairs and affine planes."""
from itertools import combinations, product

from one_activation_body_for_all_hashes_and_parity_masks import Alphabet, parity


def forms(r,D):
    """r blocks of D bits. A test picks two independent labels per block."""
    return tuple(sum(1<<(i*D+j) for j in I)
                 for i in range(r) for size in (1,2)
                 for I in combinations(range(D),size))


def pair_test(choices,D):
    fixed=[]
    for i,(u,v) in enumerate(choices):
        if not (0<=u<v<1<<D):
            raise ValueError("supply distinct labels in sorted order")
        a=(u^v)&-(u^v)
        for j in range(D):
            f=1<<j
            if f==a:
                continue
            g=f^(a if (u^v)&f else 0)
            fixed.append((g<<(D*i),parity(g&u)))
    return fixed


def small_flat(d,flat):
    """Any point, pair or plane from coordinate tests of width at most 3."""
    if len(set(flat)) not in (1,2,4) or len(set(flat))!=len(flat):
        raise ValueError
    center=flat[0]
    labels=[x^center for x in flat]
    if any(x^y not in labels for x,y in product(labels,repeat=2)):
        raise ValueError
    basis={0:0}
    fixes=[]
    for j in range(d):
        column=sum(((x>>j)&1)<<k for k,x in enumerate(labels))
        if column in basis:
            g=(1<<j)|basis[column]
            fixes.append((g,parity(g&center)))
        else:
            basis.update({column^u:(1<<j)|v for u,v in list(basis.items())})
    assert len(basis)==len(labels) and all(g.bit_count()<=3 for g,_ in fixes)
    return fixes


def threshold(m,w):
    """Round a maximizer down on a dyadic mesh. No floating point required."""
    if m<1:
        raise ValueError
    if m==1:
        return 1<<w
    lo,hi=0,1<<w
    while lo+1<hi:
        t=(lo+hi)//2
        if 2*(2*((1<<w)-t))**(m-1) >= ((2<<w)-t)**(m-1):
            lo=t
        else:
            hi=t
    return lo


def keep(x,seed,field,cut):
    """Pre-gate retention of an original word under an m-wise independent seed."""
    value=0
    for a in reversed(seed):
        value=field.mul(value,x)^a
    return value<cut


def hashed(n,m,bits,rng):
    field=Alphabet(max(n,bits))
    seed=[rng.getrandbits(field.degree) for _ in range(m)]
    cut=threshold(m,field.degree)
    return lambda x:keep(x,seed,field,cut)
