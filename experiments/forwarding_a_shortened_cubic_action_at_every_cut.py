"""Retain each old message and each local sign. Test all masks and words."""
from fractions import Fraction
from collections import Counter
from a_uniform_cubic_mask_correlated_with_two_private_inputs import hidden


def run(bits):
    h=bits-1
    sign=hidden(bits)[0][:,::2]
    assert sign.shape==(2**bits,2**h)
    ranks=[Counter() for _ in range(h-1)]
    for row in sign:
        const=int(row[0]<0)
        unary=[const^int(row[1<<i]<0) for i in range(h)]
        later=[sum((const^unary[i]^unary[j]^int(row[(1<<i)+(1<<j)]<0))<<j
                   for j in range(i+1,h)) for i in range(h)]
        records=[Counter() for _ in ranks]
        for word,target in enumerate(row):
            old,b=0,const
            for i in range(h):
                x=(word>>i)&1
                # Local gates need only their own bit, old register and mask.
                b^=x&(unary[i]^((old>>i)&1))
                msg=old&~(1<<i)
                if x:
                    msg^=later[i]
                if i<h-1:
                    records[i][msg]+=1
                old=msg
            assert old==0 and 1-2*b==target
        for j,hist in enumerate(records):
            r=len(hist).bit_length()-1
            assert len(hist)==1<<r and set(hist.values())=={1<<(h-r)}
            ranks[j][r]+=1
    sum_charge=Fraction()
    penalty=Fraction()
    for j,row in enumerate(ranks,1):
        ell=min(j,h-j)
        assert max(row)<=ell
        loss=Fraction(sum((2**(ell-r)-1)*p for r,p in row.items()),len(sign))
        assert loss==Fraction((1<<ell)-1,1<<(h-ell))
        penalty+=loss/2
        sum_charge+=Fraction(sum(r*p for r,p in row.items()),2*len(sign))
    assert penalty<=Fraction(5,6)
    assert sum_charge>=Fraction(h*h//4,2)-penalty
    print(bits,len(sign)*len(sign[0]),"all prefix actions",sum_charge,"penalty",penalty)


if __name__=="__main__":
    for bits in (3,5,7,9):
        run(bits)
