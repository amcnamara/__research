"""Build controls for shared triples. The selector parser receives none of the signs here."""
from itertools import product,combinations
from math import prod
from types import SimpleNamespace
from a_third_selector_at_each_prism_attachment import encode,cell,truth
from private_release_cells_at_the_prism_marker import OrderedPair,OrderedExtension,First,forward,branch_measure
from check_two_selector_boundaries_in_a_prism_guard import budget,excess,propagated_cost

def signs(edge,rhs=1):
    return tuple(tuple(x if not b else -x for x,b in zip(edge,word))
          for word in product((0,1),repeat=3) if sum(word)%2!=rhs)


def affine(n,eqs):
    ternary=[]
    for edge,rhs in eqs:
        rows = signs(edge,rhs)
        ternary.extend(rows+(rows[0],))
    return build(n,ternary)


def build(n,ternary):
    N,rows=encode(n+1,ternary)
    z,p,q,r = range(n+1,n+5)
    binary = [(z,i) for i in range(1,n+1)]+[(z,p),(-p,q),(z,-q),(-q,r),(-r,p),(-z,r)]
    return N,tuple(binary)+rows[n+4:]


def one():
    return affine(3,[((1,2,3),1)])

def twins(good):
    signed = list(signs((1,2,3),1))
    for row in signs((1,2,3),0):
        # Each odd excluded corner moves to an adjacent even one on YES.
        if good:
            row = (1,2,3) if row!=(-1,-2,-3) else (-1,-2,3)
        signed.append(row)
    n,rows=build(4,signed)
    # y=1 copies x1 along a private triangle. y=0 frees both new bits.
    u,v=n+1,n+2
    return v,rows+((-4,-1,u),(-4,-u,v),(-4,-v,1))


def core_counts():
    W=truth(9,cell(),0)
    return {s:sum(all(b or w>>(3*i)&3 for i,b in enumerate(s)) for w in W)
            for s in product((0,1),repeat=3)}


def weights(kind):
    table = core_counts()
    n,rows=one() if kind=="one" else twins(kind=="yes")
    counts = {}
    offset=3 if kind=="one" else 4
    k=5 if kind=="one" else 8
    for bits in product((0,1),repeat=offset):
        contacts = [rows[offset+6+30*i+27:offset+6+30*(i+1)] for i in range(k)]
        number = prod(table[tuple(int(bits[abs(c[0])-1]==(c[0]>0)) for c in piece)] for piece in contacts)
        if kind!="one":
            number *= 1 if bits[3] else 4
        if number:
            counts[bits]=number
    return counts

def torus(side,bad=False):
    # Cell (i,j) has an internal edge and two edges to neighboring cells.
    assert side>=3
    def triple(i,j):
        a = 3*((i%side)*side+j%side)+1
        return a,a+1,a+2
    eqs = []
    for i,j in product(range(side),repeat=2):
        left = triple(i,j)
        right = (left[0],triple(i+1,j)[1],triple(i,j+1)[2])
        eqs.extend(((left,int(not (bad and not i and not j))),(right,1)))
    return 3*side**2,tuple(eqs)


if __name__=="__main__":
    for label in ("one","yes","no"):
        weights_here = weights(label)
        print("label, slots, total",label,weights_here,sum(weights_here.values()))
    print("core",core_counts())
