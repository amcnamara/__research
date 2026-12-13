"""The paired printer has 1120 free changes at m=28. Test every permutation."""
from check_the_conflicts_of_paired_demand_rows import Paired
from four_changed_labels_in_two_binary_field_charts import survivors
from read_one_integer_from_numbered_syndrome_rows import moduli


if __name__=='__main__':
    p=Paired(0,3,reverse=2)
    assert p.m==28 and len(p.free)==1120 and p.L==2491143
    f=next(moduli(1<<p.m))
    assert f==268435459
    candidates=survivors(f,p.L,True,order=17895697)
    assert len(candidates)==799<len(p.free)
    assert all(2*(len(private)+end-start)<=15000
               for (_,q),(_,_,private,start,end) in p.parts.items() if q==3)
