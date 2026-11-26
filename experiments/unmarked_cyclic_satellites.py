"""Check local cable fillings on cycle lattices and recover gains from lifted pages."""
from itertools import combinations
from math import gcd

from cyclic_branched_link_homology import face_orbits, row_basis
from cyclic_positive_braid_spheres import exact_determinant, nested_page


def satellite_matrix(n,winding,twist,longitude):
    # Chord i,j generates the four-edge cycle ij-i0-0j+00 on K_w,N.
    chords=[(i,j) for i in range(1,winding) for j in range(1,n)]
    index={edge:k for k,edge in enumerate(chords)}
    result=[]
    for k,(i,j) in enumerate(chords):
        row=[0]*len(chords)
        row[k]-=1
        for u,v,sgn in ((i,j,1),(i,0,-1),(0,j,-1),(0,0,1)):
            edge=((u+twist)%winding,(v+longitude+twist)%n)
            if edge in index:
                row[index[edge]]+=sgn
        result.append(row)
    return result


def check_satellites():
    trials=0
    for n in range(2,10):
        for w in range(1,7):
            if gcd(n,w)!=1:
                continue
            for q in (-1,1,2):
                if gcd(q,w)!=1:
                    continue
                for b in range(n):
                    matrix=satellite_matrix(n,w,q,b)
                    copies=gcd(n,b+q)-1
                    assert abs(exact_determinant(matrix))==w**copies
                    for p in (2,3,5):
                        expected=copies if w%p==0 else 0
                        assert len(matrix)-len(row_basis(matrix,p))==expected
                    trials+=1
    return trials


def weights_and_twists(n,taps):
    # Project the explicitly lifted rotation system to the plane graph. Trace
    # its face boundaries to recover signed weights and identify containment.
    rotations,owners,_=nested_page(n,taps,True)
    at={d:v for v,row in enumerate(rotations) for d in row}
    base=[[2*((d//2)//n)+(d%2) for d in row] for row in rotations[::n]]
    faces=face_orbits(base)
    face_at={d:i for i,row in enumerate(faces) for d in row}
    number_edges=sum(map(len,base))//2
    voltages=[at[2*(e*n)+1]%n for e in range(number_edges)]
    gains=[sum((1-2*(d%2))*voltages[d//2] for d in row)%n for row in faces]
    exterior=gains.index(1)
    masks={exterior:0}
    queue=[exterior]
    for i in queue:
        for d in faces[i]:
            j=face_at[d^1]
            owner=owners[(d//2)*n]
            flip=(1<<(owner//n)) if owner>=0 else 0
            mask=masks[i]^flip
            if j not in masks:
                masks[j]=mask
                queue.append(j)
            assert masks[j]==mask
    strands=[((-g)%n,masks[i]) for i,g in enumerate(gains) if i!=exterior]
    assert all(gcd(w,n)==1 for w,_ in strands)
    assert sum(w for w,_ in strands)%n==1
    for c in range(3):
        assert sum(w for w,s in strands if s&(1<<c))%n==0
    return strands


def check_compiled():
    checked=0
    for n in (5,7,11,35):
        for taps in ([0],[1,2,3],[0,1,n-1]):
            strands=weights_and_twists(n,taps)
            double_crossings=0
            for i,(w,s) in enumerate(strands):
                b=sum(v*(1+(s&t).bit_count()) for j,(v,t) in enumerate(strands)
                      if j!=i)
                assert (b-1+w*(1+s.bit_count()))%n==0
                assert gcd(b-1,n)==1
                double_crossings+=w*b
            assert double_crossings>=2*n
            checked+=1
    return checked


def check_orders():
    trials=0
    for n in (3,5,7,9,11):
        for s in range(1,min(6,n+1),2):
            for taps in combinations(range(n),s):
                h=s+1
                matrix=[[h*(i==j)+int((i-j)%n in taps)
                         for j in range(n)] for i in range(n)]
                norm=abs(exact_determinant(matrix))//(h+s)
                assert (2*s+1)**(n-2)<=norm**2<=(2*s+1)**(2*(n-1))
                trials+=1
    return trials


if __name__=='__main__':
    print(f"{check_satellites()} integral local cable determinants with field ranks; "
          f"{check_compiled()} full-branch longitude/diagram tests; "
          f"{check_orders()} integral sphere order bounds")
