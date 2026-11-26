"""Check the weight field on one color class and exact bipartite readout correction."""
from itertools import product

from diagonal_cut_projection import Model


def powers_basis(x,m):
    space = {0:0}
    p,j = 1,0
    while p not in space:
        space.update({v^p:s | (1<<j) for v,s in list(space.items())})
        p = m.mul[p][x]
        j += 1
    return space


def prefix_sum(mask,beta,m):
    p = 1
    result = 0
    while mask:
        if mask&1:
            result ^= p
        mask >>= 1
        p = m.mul[p][beta]
    return result


def main():
    for degree in range(2,7):
        pure = obstructed = translations = 0
        for a in range(2,1<<degree):
            m = Model(a,degree)
            beta = m.mul[a][a^1]
            F = powers_basis(a,m)
            E = powers_basis(beta,m)
            for b in range(2):
                star = 0
                for z in range(2):
                    star ^= m.product(m.edge(a,z,t) for t in (0,0,0,b))
                assert star == (beta if b else 1)
            for v,mask in E.items():
                assert prefix_sum(mask,beta,m)==v
            if a in E:
                assert F.keys()==E.keys()
                for x,b,c in product(F,range(2),range(2)):
                    entry = 0
                    for y in range(2):
                        desired = m.edge(a,y,c)
                        synth = prefix_sum(E[desired],beta,m)
                        entry ^= m.mul[m.edge(x^a,b,y)][synth]
                    assert entry == m.edge(x,b,c)
                    translations += 1
                pure += 1
            else:
                assert len(F)==len(E)**2
                conj = a
                for _ in range(len(E).bit_length()-1):
                    conj = m.mul[conj][conj]
                assert conj==a^1
                obstructed += 1
        print('field size, pure points, obstructed points, corrected entries',
              1<<degree,pure,obstructed,translations)


if __name__=='__main__':
    main()
