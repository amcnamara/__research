"""Compare the full ternary parity group with scalar signs on a signed 15+15 kernel control."""

from itertools import combinations,product
from random import Random

from check_even_output_directions_and_modal_signed_subsystems import mixed_chain
from check_pivots_from_received_row_parities import faces, labelled, make_star, signed_rhs
from inferring_pauli_operators_from_signed_clause_parities import full_literal_parities,infer,quotient_labels
from rounding_named_pauli_clause_measurements import ordinary_loss
from synthesizing_pauli_clause_updates import binary_system


def genuine_shape():
    rows,_=mixed_chain(1)
    sites=sorted({abs(v) for _,a,b in rows for v in (a,b)})
    pivots=sorted({abs(p) for p,_,_ in rows})
    names=sorted(sites+pivots)
    label,k=quotient_labels(names,full_literal_parities(rows))
    assert k==2 and all(label[p]==0 for p in pivots)
    assert all(label[abs(a)]==label[abs(b)] for _,a,b in rows)
    by={p:[] for p in pivots}
    for p,a,b in rows:
        by[abs(p)].append((p,a,b))
    ix={v:i for i,v in enumerate(sites)}
    binary=[]
    for star in by.values():
        assert len(star)==30 and sum(p<0 for p,_,_ in star)==15
        mask=0
        negatives=0
        for p,a,b in star:
            mask^=(1<<ix[abs(a)])^(1<<ix[abs(b)])
            negatives+=(a<0)+(b<0)
        signed_sum=60-2*negatives
        assert signed_sum%2==0 and (signed_sum//2)%2==negatives%2
        binary.append((mask,1^(negatives%2)))
    assert binary_system(binary,len(sites))[0] is None and infer(rows) is None
    coherent=[(p,a,abs(b)*(-1 if ((p<0)+(a<0))%2==0 else 1)) for p,a,b in rows]
    assert not ordinary_loss(coherent,dict.fromkeys(names,0))
    positive=infer(coherent)
    assert positive is not None and all(rhs==0 for _,rhs in full_literal_parities(coherent))
    return len(rows),len(pivots),len(sites),k,positive[0]


def two_triangles():
    scopes=[(p,i,j) for p in (3,4) for i,j in ((0,1),(1,2),(2,0))]
    ok={tuple(sum(bits[v] for v in row)%2 for row in scopes) for bits in product((0,1),repeat=5)}
    results=[]
    for r in (4,8):
        def mul(a,b):
            s,t=divmod(a,r);u,v=divmod(b,r)
            return (s^u)*r+(t+(-1)**s*v)%r
        invol=[g for g in range(2*r) if mul(g,g)==0]
        found=set()
        for w in product(invol,repeat=5):
            phase=[]
            for row in scopes:
                a,b,c=(w[v] for v in row)
                if any(mul(p,q)!=mul(q,p) for p,q in combinations((a,b,c),2)):
                    break
                t=mul(mul(a,b),c)
                if t not in (0,r//2):
                    break
                phase.append(int(bool(t)))
            else:
                found.add(tuple(phase))
        assert found==ok
        results.append((2*r,len(invol)**5,len(found)))
    return results


def folded_operator_certificates():
    laws = faces()
    rng = Random(163)
    counts = (15, 15)
    proofs = evaluated = noncommuting = 0
    for missing, u in product(range(1, 6), range(3)):
        graphs = [laws[missing, u, f] for f in (1, 2)]
        target = make_star(counts, 60, graphs, (), rng)
        forced = []
        for sign in range(2):
            slot = 15 * sign
            _, a, b, _, first, second = target[slot]
            c = next(v for v in range(256) if (a,v) in graphs[sign] and (v,b) in graphs[sign])
            third, j, k = sorted(set(range(60)) - {first,second})[:3]
            v, w = rng.choice(list(graphs[1-sign]))
            common = (1-sign, v, w, graphs[1-sign][v,w][0], j, k)
            sides = [(sign, a, c, graphs[sign][a,c][0], first, third),
                     (sign, c, b, graphs[sign][c,b][0], third, second)]
            aux = [make_star(counts, 60, graphs, (side, common), rng) for side in sides]
            rows, _ = labelled([target, *aux])
            used = [rows[slot]]
            for offset, star, side in zip((30,60), aux, sides):
                used.extend(rows[offset + star.index(edge)] for edge in (side, common))
            (p,a,b), (p1,a1,c), (q1,d,e), (p2,c2,b2), (q2,d2,e2) = [
                tuple(map(abs,row)) for row in used]
            assert (a,b,c,d,e,p1,p2) == (a1,b2,c2,d2,e2,q1,q2)
            assert len({a,b,c,d,e,p,p1,p2}) == 8
            bits = list(map(signed_rhs, used))
            forced.append(sum(bits)%2)
            # Reflections of a square, with its half-turn as the central sign.
            def mul(x,y):
                sx,rx = divmod(x,4)
                sy,ry = divmod(y,4)
                return 4*(sx^sy)+(rx+(-1)**sx*ry)%4
            def phased(x,h):
                return mul(2*h,x)
            involutions = [x for x in range(8) if mul(x,x)==0]
            for C,D,E in product(involutions,repeat=3):
                L = mul(D,E)
                if L!=mul(E,D) or mul(C,L)!=mul(L,C):
                    continue
                Z1, Z2 = phased(L,bits[2]), phased(L,bits[4])
                A, B = phased(mul(Z1,C),bits[1]), phased(mul(C,Z2),bits[3])
                Z = phased(mul(A,B),bits[0])
                values = {a:A,b:B,c:C,d:D,e:E,p:Z,p1:Z1,p2:Z2}
                for row, bit in zip(used,bits):
                    x,y,z = [values[abs(v)] for v in row]
                    assert all(mul(s,t)==mul(t,s) for s,t in combinations((x,y,z),2))
                    assert mul(mul(x,y),z)==2*bit
                assert Z==2*forced[-1]
                noncommuting += any(mul(C,v)!=mul(v,C) for v in (D,E))
                evaluated += 1
            proofs += 1
        assert forced==[0,1]
    assert noncommuting
    return proofs,evaluated,noncommuting


def solvable_group_control():
    def mul(a,b):
        return tuple(sum(a[2*i+k]*b[2*k+j] for k in range(2))%3 for i,j in product(range(2),repeat=2))
    one=(1,0,0,1)
    group={a for a in product(range(3),repeat=4) if (a[0]*a[3]-a[1]*a[2])%3}
    inv={a:next(b for b in group if mul(a,b)==one) for a in group}
    def generated(gens):
        hit={one}
        todo=[one]
        while todo:
            g=todo.pop()
            for h in gens:
                z=mul(g,h)
                if z not in hit:
                    hit.add(z);todo.append(z)
        return hit
    def commutators(g,h):
        return generated({mul(mul(a,b),mul(inv[a],inv[b])) for a,b in product(g,h)})
    assert generated({g for g in group if mul(g,g)==one})==group
    derived=[group]
    while len(derived[-1])>1:
        derived.append(commutators(derived[-1],derived[-1]))
    fixed=commutators(group,derived[1])
    assert fixed==derived[1] and (2,0,0,2) in fixed
    return list(map(len,derived)),len(fixed)


if __name__=="__main__":
    print("Signed rows, pivots, exterior sites, unsigned nullity, coherent-sign width",genuine_shape())
    print("Indexed folded certificates, dihedral evaluations and noncommuting crossings",folded_operator_certificates())
    print("Dihedral orders, full operator assignments and attainable six-row sign targets",two_triangles())
    print("Separate GL(2,3) derived orders and persistent lower-central order",solvable_group_control())
