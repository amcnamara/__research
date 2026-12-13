"""Outward integer tests of the mixed-degree comparison on a five-child tree.

The knot arrays have 2, 6, 26, 126 and 626 entries. No array indexed by
the full terminal layer is involved. Log convexity uses cross products.
"""

from fractions import Fraction as F
from math import prod


S = 10**32
N = 2*5**8


def datum(d):
    return (S>>d,)*2


def merge(seq):
    children = tuple(seq)
    n = S**(len(children)+1)
    return n//prod(S+b for _,b in children),-(-n//prod(S+a for a,_ in children))


def odds_box(box):
    lo,hi = box
    return F(lo,S),F(hi,S)


def chain(d):
    seq = [datum(d)]
    for _ in range(8):
        seq.append(merge(5*[seq[-1]]))
    return seq


def inequalities():
    full,ordinary,short,free = map(chain,(9,8,6,0))
    # Replacing one shortened group and four most favorable groups
    # by five ordinary groups can only increase the final width.
    for i in range(8):
        if i%2==0:
            assert (S+short[i][0])*(S+full[i][0])**4 > (S+ordinary[i][1])**5
        else:
            assert (S+short[i][1])*(S+full[i][1])**4 < (S+ordinary[i][0])**5
    # Each subtree may use its own ratio (L,U) from the comparison tree.
    boxes = []
    for i in range(9):
        if i%2:
            boxes.append((odds_box(free[i]),
                          (F(short[i][0],S),F(full[i][1],S))))
        else:
            boxes.append(((F(full[i][0],S),F(short[i][1],S)),odds_box(free[i])))
    (l,L),(u,U) = boxes[8]
    small,big = l/U*((1+2*u)/(1+2*L))**2,L/u*((1+2*U)/(1+2*l))**2
    assert 0<small<=big<1
    for i in reversed(range(8)):
        if not i:
            # A shared leaf with an additional unit parent can use L=1/256.
            exposure = F(2,257)/small
            assert exposure<F(1,25) and 33**25>2*32**25
        (l,L),(u,U) = boxes[i]
        small,big = l*(1+U)/(U*(1+l)*big),L*(1+u)/(u*(1+L)*small)
        assert 0<small<=big<1
        if i==1:
            assert big<F(1,2) and 65**10<2*64**10
            print("parent exponent interval",float(small),float(big))
    print("leaf exponent interval",float(small),float(big),"shared upper",float(exposure))
    return free[-1]


def knots():
    layer = [datum(9),datum(8)]
    for i in range(0,9,2):
        assert len(layer)==5**(i//2)+1
        assert all(b<c for (_,b),(c,_) in zip(layer,layer[1:]))
        for (a,_),(_,b),(c,_) in zip(layer,layer[1:],layer[2:]):
            assert (S+b)**2<(S+a)*(S+c)
        print("height",i,"knots",len(layer))
        if i==8:
            return layer
        via = [merge(5*[row]) for row in layer]
        for (_,a),(b,_),(_,c) in zip(via,via[1:],via[2:]):
            assert (S+a)*(S+c)<(S+b)**2
        result = []
        for j in range(5*(len(layer)-1)+1):
            t,r = divmod(j,5)
            result.append(merge(via[t+(v<r)] for v in range(5)))
        layer = result


def certificate():
    free = inequalities()
    row = knots()
    k = N-750555
    i,r = divmod(k,1250)
    assert (i,r)==(24,695)
    low = F((1250-r)*row[i][0]+r*row[i+1][0],1250*S)
    high = F(free[1],S)
    width = 1/(1+2*low)-1/(1+2*high)
    assert width<F(499999999884,10**12)
    assert width/2+F(1,1<<(12*2+11))<F(1,4)
    print("upper width",float(width),"after heat and grid",float(width/2+F(1,1<<35)))


if __name__=="__main__":
    certificate()
