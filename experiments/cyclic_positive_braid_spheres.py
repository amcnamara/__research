"""Lift the planar pages of positive four-twist braids and calculate closed H1."""
from collections import deque

from cyclic_branched_link_homology import bouquet, face_orbits, page_from_curves, pairing_rows, row_basis


def nested_page(order,taps,full):
    h=len(taps)+1+((len(taps)+1)%2)
    terms=list(taps)+[0]*h
    m=2*len(terms)
    outer=list(range(m))
    deep=[m,m+1]
    # b enters the inner circle on its first dip through the outer circle.
    cycles=[deep,outer,[outer[0]]+deep+outer[1:]]
    outer_offsets=[u+i for u in terms for i in (0,1)]
    offsets=[[0,0],[0]*m,[outer_offsets[0],0,1]+outer_offsets[1:]]
    return page_from_curves(order,cycles,offsets,m+2,3,full)


def exact_determinant(matrix):
    """Bareiss elimination with row pivoting on integral matrices."""
    a=[r.copy() for r in matrix]
    if not a:
        return 1
    sign=den=1
    for j in range(len(a)-1):
        i=next((i for i in range(j,len(a)) if a[i][j]),None)
        if i is None:
            return 0
        if i!=j:
            a[i],a[j]=a[j],a[i]
            sign=-sign
        pivot=a[j][j]
        for row in a[j+1:]:
            val=row[j]
            if val or pivot!=den:
                for k in range(j+1,len(a)):
                    row[k]=(row[k]*pivot-val*a[j][k])//den
            row[j]=0
        den=pivot
    return sign*a[-1][-1]


def closed_order(faces,outputs):
    """Eliminate face boundaries via a spanning tree in the connected dual."""
    width=len(outputs)
    dual=[[] for _ in faces]
    for j in range(width):
        ends=[i for i,row in enumerate(faces) if row[j]]
        if ends:
            assert len(ends)==2
            u,v=ends
            dual[u].append((v,j))
            dual[v].append((u,j))
    parent={0:None}
    todo=[0]
    for u in todo:
        for v,j in dual[u]:
            if v not in parent:
                parent[v]=(u,j)
                todo.append(v)
    assert len(todo)==len(faces)
    tree={edge for item in parent.values() if item for _,edge in (item,)}
    kept=[j for j in range(width) if j not in tree]
    subtotal=[[row[j] for j in kept] for row in faces]
    projection={}
    for child in reversed(todo[1:]):
        up,j=parent[child]
        sign=faces[child][j]
        assert abs(sign)==1
        projection[j]=[-sign*v for v in subtotal[child]]
        subtotal[up]=[x+y for x,y in zip(subtotal[up],subtotal[child])]
    assert not any(subtotal[0])
    action=[]
    for i in kept:
        row=outputs[i]
        out=[row[j] for j in kept]
        for j,col in projection.items():
            if row[j]:
                out=[x+row[j]*y for x,y in zip(out,col)]
        action.append(out)
    return abs(exact_determinant(action))


def positive_cover(order,taps,full=False):
    """Compute the coinvariants of deck * T_a1 * T_a2 * T_b on capped H1."""
    rotation, owners, surface_rank = nested_page(order,taps,full)
    word=bouquet(rotation)
    chords=[d//2 for d in word if d%2==0]
    places={e:i for i,e in enumerate(chords)}
    where={d:v for v,row in enumerate(rotation) for d in row}
    # Store the upward path to a tree root, as boundary-oriented darts.
    up={}
    todo=deque([0])
    while todo:
        v=todo.popleft()
        for d in rotation[v]:
            w=where[d^1]
            if d//2 not in places and w!=0 and w not in up:
                up[w]=d^1
                todo.append(w)
    def lifted_edge(e):
        return e-e%order+(e+1)%order
    curves=[[] for _ in range(3*order)]
    for e,i in places.items():
        if owners[e]>=0:
            curves[owners[e]].append(i)
    rows,mutual=pairing_rows(word,owners,order,3)
    faces=[]
    for f in face_orbits(rotation):
        row=[0]*len(chords)
        for d in f:
            if d//2 in places:
                row[places[d//2]]+=1-2*(d%2)
        faces.append(row)
    outputs=[]
    for e,x in zip(chords,rows):
        # Lift deck-translates of the full directed fundamental cycle.
        v,w=where[2*e],where[2*e+1]
        translated=[0]*len(chords)
        def add(d,sign):
            y=lifted_edge(d//2)
            if y in places:
                translated[places[y]]+=sign*(1-2*(d%2))
        add(2*e,1)
        for tip,sgn in ((w,1),(v,-1)):
            while tip:
                d=up[tip]
                add(d,sgn)
                tip=where[d^1]
        translated[places[e]]-=1
        # B followed by the two disjoint A-twists. Push each increment one sheet.
        x=x.copy()
        for start,end in ((2*order,3*order),(0,2*order)):
            for j in range(start,end):
                amount=x[j]
                if amount:
                    x=[u+amount*v for u,v in zip(x,mutual[j])]
                    for k in curves[lifted_edge(j)]:
                        translated[k]+=amount
        outputs.append(translated)
    # Cap faces first or quotient their boundaries simultaneously with phi-I.
    # The one outer boundary may be capped without changing H1.
    for prime in (2,101):
        assert len(chords)-len(row_basis(faces,prime))==surface_rank
        actual=len(chords)-len(row_basis(faces+outputs,prime))
        h=len(taps)+1+((len(taps)+1)%2)
        f=[[h*(i==j)+int((i-j)%order in taps) for j in range(order)]
           for i in range(order)]
        norm=[[sum(x*y for x,y in zip(u,v)) for v in f] for u in f]
        # Strip the possible identity-character kernel for the comparison prime.
        expected=order-len(row_basis(norm,prime))-int((h+len(taps))%prime==0)
        assert actual==expected, (order,taps,prime,actual,expected)
    if full:
        # For fully branched meridians each inner face has just one lift.
        strands=len(faces)-1
        assert surface_rank==(strands-1)*(order-1)
        norm=abs(exact_determinant(f))//(h+len(taps))
        expected_order=order**(strands-1)*norm**2
        assert closed_order(faces,outputs)==expected_order
    return 2


if __name__=="__main__":
    positive_checks=0
    for n,taps in ((3,[0]),(5,[0,1,2]),(7,[0,1,3]),(9,[0,3,6])):
        positive_checks+=positive_cover(n,taps)
    full_cases=[(3,[0]),(3,[0,1,2]),(5,[0,1,2]),(7,[0,1,3])]
    for n,taps in full_cases:
        positive_checks+=positive_cover(n,taps,True)
    print(f"{positive_checks} positive-braid closed-cover Betti ranks and {len(full_cases)} exact integral orders")
