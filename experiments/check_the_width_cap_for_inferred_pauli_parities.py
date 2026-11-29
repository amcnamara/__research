"""Check the qubit-cap reduction from graph coloring on full ternary parity contexts."""

from itertools import combinations, product

from check_qubit_thresholds_for_classical_sat_rounding import line_rows
from inferring_pauli_operators_from_signed_clause_parities import (
    full_literal_parities, infer, infer_within, verify,
)
from rounding_named_pauli_clause_measurements import multiply, symplectic


class ColorPresentation:
    def __init__(self,vertices,edges,width):
        self.count=vertices
        self.relations=[]
        self.squares=[]
        self.products=[]
        self.anchors=[(self.site(),self.site()) for _ in range(width-1)]
        for a,b in self.anchors:
            self.anticommute(a,b)
        for pair,other in combinations(self.anchors,2):
            for a,b in product(pair,other):
                self.commute(a,b)
        for v in range(1,vertices+1):
            for a,b in self.anchors:
                self.commute(v,a)
                self.commute(v,b)
        for u,v in edges:
            self.anticommute(u,v)
        self.clauses=line_rows((*scope,t) for scope,t in self.relations)

    def site(self):
        self.count+=1
        return self.count

    def commute(self,a,b):
        c=self.site()
        self.products.append((a,b,c))
        self.relations.append(((a,b,c),0))

    def anticommute(self,a,e):
        b,c,d,f,g,h,i=[self.site() for _ in range(7)]
        self.squares.append((a,b,c,d,e,f,g,h,i))
        for scope,phase in [((a,b,c),0),((d,e,f),0),((g,h,i),0),((a,d,g),0),((b,e,h),0),((c,f,i),1)]:
            self.relations.append((scope,phase))

    def color_certificate(self,colors,width):
        axes=[(1<<width),1,1|(1<<width)]
        words={v:(axes[c],0) for v,c in enumerate(colors,1)}
        for j,(a,b) in enumerate(self.anchors,1):
            words[a],words[b]=(1<<(width+j),0),(1<<j,0)
        def fused(a,b):
            p,s=words[a]
            q,t=words[b]
            phase=multiply(p,q,width)
            assert phase%2==0
            return p^q,s^t^(phase//2)
        for a,b,c in self.products:
            words[c]=fused(a,b)
        for a,b,c,d,e,f,g,h,i in self.squares:
            x,y=words[a][0],words[e][0]
            assert symplectic(x,y,width)
            available=[v for v in range(1,1<<(2*width)) if not symplectic(x,v,width) and not symplectic(y,v,width)]
            pair=next((u,v) for u,v in combinations(available,2) if symplectic(u,v,width))
            words[b],words[d]=(pair[0],0),(pair[1],0)
            for l,r,z in ((a,b,c),(d,e,f),(a,d,g),(b,e,h),(g,h,i)):
                words[z]=fused(l,r)
        return words


def literal_squares():
    k=2
    ext=set()
    cases=0
    for a,b,d,e in product(range(16),repeat=4):
        pairs=[(a,b),(d,e),(a,d),(b,e)]
        if any(symplectic(p,q,k) for p,q in pairs):
            continue
        c,f,g,h=[p^q for p,q in pairs]
        if symplectic(g,h,k) or symplectic(c,f,k):
            continue
        phase=sum(multiply(p,q,k) for p,q in pairs)+multiply(g,h,k)+multiply(c,f,k)
        if phase%4==2:
            ext.add((a,e))
        cases+=1
    assert ext=={(a,e) for a,e in product(range(16),repeat=2) if symplectic(a,e,k)}
    return cases,len(ext)


def actual_reductions():
    results=[]
    for n,edges,colors in [(3,list(combinations(range(1,4),2)),[0,1,2]),
                           (4,list(combinations(range(1,5),2)),None),
                           (5,[(i+1,(i+1)%5+1) for i in range(5)],[0,1,0,1,2]),
                           (18,[(i,i+1) for i in range(1,18)],[i%2 for i in range(18)])]:
        for q in (2,3):
            form=ColorPresentation(n,edges,q)
            k,ops=infer(form.clauses)
            assert verify(form.clauses,form.relations,k,ops)
            if colors is not None:
                supplied=form.color_certificate(colors,q)
                assert verify(form.clauses,form.relations,q,supplied)
            else:
                assert all(any(c[u-1]==c[v-1] for u,v in edges) for c in product(range(3),repeat=n))
            results.append((n,q,len(form.clauses),k))
    # A full one-qubit search on the standalone square exhausts four images of each of four generators.
    square=ColorPresentation(2,[(1,2)],1)
    assert infer(square.clauses)[0]==2
    assert infer_within(square.clauses,full_literal_parities(square.clauses),1) is None
    return results


if __name__=="__main__":
    print("Consistent unsigned square configurations and ordered forced anticommuting pairs",literal_squares())
    print("Graph vertices, cap, printed clauses and recovered unconstrained widths",actual_reductions())
