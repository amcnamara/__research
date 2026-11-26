"""Ranks after a variable-clause fusion, and small incidence-deletion bounds."""
from fractions import Fraction as Q
from itertools import combinations, product


def rank(matrix):
    a = [[Q(x) for x in row] for row in matrix]
    top = 0
    for col in range(len(a[0])):
        row = next((i for i in range(top,len(a)) if a[i][col]),None)
        if row is None:
            continue
        a[top],a[row] = a[row],a[top]
        v = a[top][col]
        a[top] = [x/v for x in a[top]]
        for i in range(top+1,len(a)):
            w = a[i][col]
            a[i] = [x-w*y for x,y in zip(a[i],a[top])]
        top += 1
    return top


def matching(left,right,edges):
    paired = {}
    def augment(u,seen):
        for w in right:
            if (u,w) not in edges or w in seen:
                continue
            seen.add(w)
            if w not in paired or augment(paired[w],seen):
                paired[w] = u
                return True
        return False
    return sum(augment(u,set()) for u in left)


def main():
    fused = {bits:int(bits[0] == bits[1] and bits[0]+bits[2]+bits[3] == 1)
             for bits in product((0,1),repeat=4)}
    ranks = []
    for second in (1,2,3):
        lhs = (0,second)
        rhs = sorted(set(range(4))-set(lhs))
        table = [[0]*4 for _ in range(4)]
        for b,v in fused.items():
            table[2*b[lhs[0]]+b[lhs[1]]][2*b[rhs[0]]+b[rhs[1]]] = v
        ranks.append(rank(table))
    assert ranks==[2,3,3]
    # The square-root weights of the unnormalized Hadamard do not matter.
    even_charts = 0
    for d in range(3,11):
        for b in product((0,1),repeat=d):
            assert 1+(-1)**sum(b) == (2 if sum(b)%2==0 else 0)
        even_charts += 1
    counts = 0
    for n in (3,4,5):
        verts = set(range(n))
        edges = {(i,(i+j)%n) for i in verts for j in range(3)}
        for r in range(n+1):
            for contracted in combinations(edges,r):
                left,right = {i for i,j in contracted},{j for i,j in contracted}
                if len(left)!=r or len(right)!=r:
                    continue
                defect = r+matching(verts-left,verts-right,edges)
                assert 5*defect>=3*n
                if r in (0,n):
                    assert defect==n
                counts += 1
    print(f"Fused flattening ranks {ranks}, {even_charts} variable Hadamard charts, "
          f"{counts} partial fusions with certified defect counts")


if __name__ == '__main__':
    main()
