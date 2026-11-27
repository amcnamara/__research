"""Exact rank and four-dimensional interpolation for the guarded ray catalogue."""

from fractions import Fraction as F
from itertools import product
from pure_clause_subspaces import (ZERO, ONE, E, add, scale, mul, dot, vsum,
                                   addvec, catalogue, verify_frame)


def inverse(x):
    a,b=x
    norm=a*a-2*b*b
    return F(a,norm),F(-b,norm)


def independent_rows(vectors):
    basis={}
    selected=[]
    for i,v in enumerate(vectors):
        row=[mul(v[a],v[b]) for a,b in ((0,0),(1,1),(2,2),(0,1),(1,2),(0,2))]
        for col,pivot in sorted(basis.items()):
            t=scale(-1,row[col])
            row=[add(x,mul(t,y)) for x,y in zip(row,pivot)]
        lead=next((j for j,t in enumerate(row) if t!=ZERO),None)
        if lead is not None:
            basis[lead]=[mul(x,inverse(row[lead])) for x in row]
            selected.append(i)
    return selected


def path_test(vectors,pairs,triads):
    # Ambient coordinates use transverse x,y, origin z, and additional w.
    origin=(*E,ZERO)
    count=0
    for cos_t,sin_t in ((1,0),(F(3,5),F(4,5)),(F(5,13),F(12,13)),(0,1)):
        for active0,active1 in product((0,1),repeat=2):
            if active0 and active1:
                length,axis=1,(1,0)
            elif active0:
                length,axis=cos_t,(cos_t,sin_t)
            elif active1:
                length,axis=sin_t,(sin_t,-cos_t)
            else:
                length,axis=0,(1,0)
            guard=(ZERO,ZERO,scale(length*axis[0],ONE),scale(length*axis[1],ONE))
            assert dot(guard,guard)==scale(active0*cos_t**2+active1*sin_t**2,ONE)
            events=[]
            for ray in vectors:
                n=dot(ray,ray)[0]
                p=[scale(F(length,n),mul(x,ray[2])) for x in ray]
                point=(p[0],p[1],scale(axis[0],p[2]),scale(axis[1],p[2]))
                assert dot(origin,point)==dot(point,point)
                events.append(point)
            for i,j in pairs:
                partial=addvec(events[i],events[j])
                assert dot(origin,partial)==dot(partial,partial)
                count+=1
            for i,j,k in triads:
                assert addvec(addvec(events[i],events[j]),events[k])==guard
                count+=1
    return count


if __name__=='__main__':
    v,p,t=catalogue()
    assert len({i for triad in t for i in triad})==33
    selected=independent_rows(verify_frame(v,p,t))
    assert len(selected)==6
    print('Independent ray dyads:',selected)
    print('Exact private interpolation checks:',path_test(v,p,t))
