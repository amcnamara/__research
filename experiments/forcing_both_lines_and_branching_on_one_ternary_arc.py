"""A ring of crossing K4 pieces, with an optional square grid on two zero arcs."""

from itertools import product
from checking_the_signed_ternary_square_witness import (
    printed_rows, transformed, Random, I, C,
)

# Arrival index -> output port. Inputs 0,3 and outputs 8,9 go outside.
SOURCE = (8,2,7,9,3,1,4,0,6,5)


def arcs(k, side=0, reflected=True):
    assert k >= 3 and (not side or side >= 4)
    for j in [k-1,*range(k-1)]:
        a,b = 8*j,8*((j+1)%k)
        yield a+SOURCE[8],b,0
        yield b+SOURCE[9],a+3,int(reflected and j+1 == k)
        for h in (1,2,4,5,6,7):
            if not (side and j == 0 and h in (6,7)):
                yield a+SOURCE[h],a+h,0
    if side:
        # Remove a torus vertex. Feed its two incoming neighbours from
        # the grid into ports 6,7 and send the original tails to the grid.
        def node(i,j):
            return 8*k + 2*((i%side)*side+(j%side)-1)
        for i,j,h in product(range(side), range(side), range(2)):
            x,y = (i+1-h)%side,(j+h)%side
            u = node(i,j)+h if i or j else SOURCE[6+h]
            v = node(x,y)+h if x or y else 6+h
            yield u,v,0


def ring(k, side=0, reflected=True):
    n = 4*k + (side*side-1 if side else 0)
    T=[]
    def emit(u,v,p):
        e=len(T)//3
        T.extend((3*u+i,3*v+p[i],e) for i in range(3))
    for u,v,r in arcs(k,side,reflected):
        emit(u,v,[((1-2*r)*(x-2*(u%2))+v%2)%3 for x in range(3)])
    assert len(T)==6*n
    for i in range(n):
        for j,h in product(range(2),repeat=2):
            emit(2*i+j,2*i+h,C if j==h==0 else I)
    return T
