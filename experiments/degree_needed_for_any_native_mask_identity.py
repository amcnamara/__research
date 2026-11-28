"""Exact small controls for the release section and uniform support obstruction."""
from itertools import product


def parity(mask, word):
    return (mask & word).bit_count() % 2


def sections(vbits, ybits):
    count=0
    for hv,hy,hs,hx,b,old in product(range(1<<vbits),range(1,1<<ybits),
                                      range(2), range(4),range(2),range(4)):
        pivot=hy & -hy
        for v in range(1<<vbits):
            y=pivot*(b^parity(hx,old)^hs^parity(hv,v))
            assert (parity(hx,old)^hs^parity(hv,v)^parity(hy,y)) == b
            count+=1
    return count


def minimum_release_degree(n,p):
    # Solve for all coefficients of polynomials that vanish at every h_y != 0.
    from recovering_the_isolated_word_from_one_mask_identity import solve
    for d in range(p+1):
        terms=[t for t in range(1<<n) if t.bit_count()<=d]
        matrix=[]
        for h in range(1<<n):
            if h & ((1<<p)-1):
                row=sum(1<<j for j,t in enumerate(terms) if (t&h)==t)
                matrix.append((row,0))
        found=solve(matrix,len(terms))
        assert (len(found)>1)==(d>=p)
        if d==p:
            assert len(found)==2


def local_mode_controls():
    # A finite directed cycle with nonzero total mod-three charge.
    target=(1,0,0,0)
    for edges in product(range(3),repeat=4):
        charges=tuple((edges[i]-edges[i-1])%3 for i in range(4))
        assert sum(charges)%3==0 and charges!=target
    for a,b,c,mode in product(range(2),repeat=4):
        hard=a or not b or c
        output=True
        actual=(not mode or hard)
        assert (output!=actual)==(mode and not hard)


if __name__=='__main__':
    for p in range(1,5):
        minimum_release_degree(6,p)
    local_mode_controls()
    print(f'{sections(4,3)} parity section evaluations and four exact minimum-support-degree tests passed.')
