"""Actual free-coordinate variations for every residue of the printed tap count."""
from functools import reduce
from operator import xor

from check_tree_width_after_pinning_the_shuffled_cubic_syndrome import (
    dummy_basis,evaluations,exponents,rank)


def action(row,basis):
    return reduce(xor,(b for i,b in enumerate(basis) if row>>i&1),0)


def main():
    m = 22
    q = 1<<m
    n0,u = 63366,64
    L = n0+2*u
    assert q//4 < 64*L <= q
    powers = exponents(m)
    assert len(powers)==q
    one = 1
    square = int(powers[(q-1)//3])
    short = (q-1)//3
    assert evaluations(powers,short,range(4))==[one,square,square^one,one]
    b = dummy_basis(powers,short,n0,u)
    assert rank(b)==2 and b[0]!=0
    # Restriction to the subfield is determined by two scalar bits.
    count = [0]*4
    for mask in range(q):
        count[((mask&square).bit_count()%2)*2+(mask&one)] += 1
    assert count==[q//4]*4
    # The first printed triple of binary forms is (1,2,3). The cyclic
    # progression of the initial tap index is -q^4 modulo three per point.
    success = {}
    for a in range(1,q-1):
        point = int(powers[a])
        if point<q//2 or point>=q-1 or point%3 in success:
            continue
        p = dummy_basis(powers,a,n0,u)
        if rank(p)<m or rank([p[0],p[1],b[0]])!=3:
            continue
        c = next(i for i in range(m) if rank([p[0],p[1],p[i],b[0]])==4)
        for x in (1,2,3):
            assert rank([action(x,p),b[0],p[c]])==3
        # If the post-omission part at numerical point zero were aligned
        # to this residue, all active occurrences of this point would align.
        residue = point*q**4%3
        assert (residue-point*q**4)%3==0
        success[residue] = (point,a,1<<c)
        if len(success)==3:
            break
    assert set(success)==set(range(3))
    print("degree-two point and fiber sizes",square,count)
    print("tap residue, high point, exponent, final mask",
          sorted((r,*data) for r,data in success.items()))
    print("L, symmetric slots, bound on fixed positions, full cells",
          L,L*(L+1)*(L+2)//6,27*L**3,q**6)
    assert all(6*L<high for high,_,_ in success.values())


if __name__=="__main__":
    main()
