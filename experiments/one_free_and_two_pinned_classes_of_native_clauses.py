"""Exact controls for canonical tetrahedron faces, free spins and two-class pins."""
from collections import Counter
from itertools import combinations, product
from gluing_local_projections_of_ternary_codewords import local

rays = [(1, 0), (0, 1), (2, 2), (1, 2)]
signs = {(0,1,2): (1,1,1), (0,1,3): (1,-1,-1), (0,2,3): (1,-1,1), (1,2,3): (1,-1,-1)}

def failed(row, word):
    return len({word[abs(l)-1] ^ (l < 0) for l in row}) == 1

def clause(vertices, types):
    ordered = sorted(vertices,key=lambda v: types[v])
    return tuple((v+1)*s for v,s in zip(ordered,signs[tuple(types[v] for v in ordered)]))

def face_controls():
    signs_by_chart = [(1,1,-1,-1), (1,-1,1,-1), (1,-1,-1,1)]
    rows = []
    for scope, coeff in signs.items():
        assert all(sum(a*rays[v][j] for a,v in zip(coeff,scope))%3==0 for j in range(2))
        row=clause(scope,range(4))
        rows.append(row)
        charts=[local([tuple((h[t]*x)%3 for x in rays[t]) for t in range(4)],row) for h in signs_by_chart]
        assert all(len(menu)==2 for menu in charts) and len(set.union(*charts))==6
    for word in product(range(2),repeat=4):
        assert sum(failed(row,word) for row in rows)==1
        assert sum(failed(row,word) for row in rows[1:]) == int(len(set(word[:3]))>1)

def compile_monotone(rows, balance=True):
    types=[]
    output=[]
    appearances={}
    segments=[]
    def site(t):
        types.append(t)
        return len(types)-1
    def packet(u,v):
        w=site(3-types[u]-types[v])
        free=site(3)
        ordered=sorted((u,v,w),key=lambda i: types[i])
        segments.append((u,v,w,free))
        for pair in combinations(ordered,2):
            output.append(clause((*pair,free),types))
    for row in rows:
        word=[]
        for t, old in enumerate(row):
            v=site(t)
            appearances.setdefault(old,[]).append(v)
            word.append(v)
        output.append(clause(word,types))
    for copies in appearances.values():
        for u,v in zip(copies,copies[1:]):
            if types[u]==types[v]:
                w=site((types[u]+1)%3)
                packet(u,w)
                u=w
            packet(u,v)
    if balance:
        while len(segments)<len(rows):
            packet(site(0),site(1))
        for _ in range(len(segments)-len(rows)):
            output.append(clause([site(i) for i in range(3)],types))
    return types,output,appearances,segments

def simplified(rows,pins):
    active=[]
    constants=0
    for row in rows:
        fixed={pins[abs(l)-1]^(l<0) for l in row if abs(l)-1 in pins}
        assert fixed
        if len(fixed)==2:
            continue
        bit=fixed.pop()
        tail=[l if bit==0 else -l for l in row if abs(l)-1 not in pins]
        if tail:
            assert len(tail)<=2
            active.append(tail)
        else:
            constants+=1
    return constants, active

def compiler_controls():
    fano=sorted({tuple(sorted((i,j,i^j))) for i,j in combinations(range(1,8),2)})
    assert min(sum(failed(row,w) for row in fano) for w in product(range(2),repeat=7))==1
    scopes=[[(1,2,3),(1,2,3)],fano,fano[1:]]
    for old in scopes:
        types,rows,copies,segments=compile_monotone(old)
        assert len(rows)<=24*len(old)
        assert max(Counter(abs(l) for row in rows for l in row).values())<=5
        assert len(rows)==len({tuple(sorted(map(abs,row))) for row in rows})
        face_counts=Counter(tuple(sorted(types[abs(l)-1] for l in row)) for row in rows)
        assert len(face_counts)==4 and len(set(face_counts.values()))==1
        for cs in product(range(2),repeat=4):
            w=[cs[t] for t in types]
            assert sum(failed(row,w) for row in rows)==len(rows)//4
        for u,v,h,d in segments:
            packet_rows=[row for row in rows if d+1 in map(abs,row)]
            for vals in product(range(2),repeat=4):
                w=[0]*len(types)
                for i,value in zip((u,v,h,d),vals):
                    w[i]=value
                assert sum(failed(row,w) for row in packet_rows)==int(len(set(vals[:3]))>1)
        # Extend every old word, including an optimum of the Fano NO. Fill
        # intermediates along each real link by their common endpoint value.
        for old_word in product(range(2),repeat=len(copies)):
            source=dict(zip(sorted(copies),old_word))
            raw=[None]*len(types)
            for name,vertices in copies.items():
                for v in vertices: raw[v]=source[name]
            for u,v,_,_ in segments:
                if raw[u] is not None and raw[v] is None: raw[v]=raw[u]
                if raw[v] is not None and raw[u] is None: raw[u]=raw[v]
            for u,v,h,d in segments:
                if raw[u] is None: raw[u]=0
                if raw[v] is None: raw[v]=raw[u]
                raw[h]=raw[u]; raw[d]=(u+d)%2
            for i,t in enumerate(types):
                if raw[i] is None: raw[i]=int(t==2)
            assert sum(failed(row,raw) for row in rows)==sum(len({source[v] for v in row})==1 for row in old)
            for a,b in combinations(range(4),2):
                pins={i:val for i,val in enumerate(raw) if types[i] in (a,b)}
                offset,cnf=simplified(rows,pins)
                misses=sum(not any(raw[abs(l)-1]^(l<0) for l in tail) for tail in cnf)
                assert misses+offset==sum(failed(row,raw) for row in rows)
    return len(scopes)

if __name__=='__main__':
    face_controls()
    print('Four face identities and three public constant charts passed.')
    print('Checked all old words, all six pin pairs, and every packet filling on',compiler_controls(),'compiled sources.')
