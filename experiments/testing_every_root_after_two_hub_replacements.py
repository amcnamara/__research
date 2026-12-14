"""The all-crossing local tests can fail at every root despite global switches."""
from testing_both_pins_of_a_switch_connected_matching_piece import (
    atom,count,enums,factors,join,route,stretched,total,witness)


def doubled():
    # Two independently marked braces joined to two vertices of one shore.
    m,F=join(*stretched(1),True)
    blocks=m-1
    pos=2*blocks
    seats=range(pos+1,pos+4)
    E=[(pos,v,0) for v in seats]
    for i in (0,1):
        def rename(x):
            return i*blocks+x-int(x==m-1)
        for a,b,c in F:
            if m-2 in (a,b):
                x=rename(b if a==m-2 else a)
                E.extend((x,v,c) for v in seats)
            else:
                E.append((rename(a),rename(b),c))
    n=pos+4
    W=enums(n,E)
    assert set().union(*W)==set(range(len(E))) and count(W)==1
    assert {total(E,J) for J in W}==set(range(4))
    B=factors({i:(u,v) for i,(u,v,c) in enumerate(E)},None)
    orders=sorted(len({u for pair in H.values() for u in pair}) for H in B)
    assert orders==[6,10,10]
    assert all(route(B,E,k,atom,atom,None) is None for k in range(3))
    whole=atom(n,E,certified=True)
    witness(n,E,whole)
    assert set(whole)==set(range(4))
    print("double",n,len(E),len(W),orders)


if __name__=="__main__":
    doubled()
