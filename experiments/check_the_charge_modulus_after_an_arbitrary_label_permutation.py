"""Check erased-modulus acquisition at the scalar, tensor, and ordered entrances."""
from itertools import product
from four_changed_labels_in_two_binary_field_charts import mul, power
from one_diagonal_for_a_hidden_binary_modulus import (
    diagonal, dimensions, literal_cube_trial, scalar_candidates,
    square, square_witness, unit_rows)
from read_one_integer_from_numbered_syndrome_rows import (
    code, field_triples, indices, moduli, recover_tensor, remainder, transform, xor)
from regular_three_check_amplification_of_binary_tensor_triples import ExactRegular
from three_sparse_checks_for_affine_prism_disclosure import TernaryLift
from shared_demand_sites_in_two_cubic_charge_graphs import Demands
from two_injections_for_growing_cubic_charge_demands import Injections


def encode(rows, forms):
    return [xor(forms[k] for k in indices(r)) for r in rows]


def scalar():
    q = 16
    for f in moduli(q):
        for length in (4,6,8):
            rows = list(unit_rows(q,f,length))
            full = list(code(q,f,length))
            assert rows == [full[z*q+(1<<j)] for z,j in product(range(q),range(4))]
            for a in range(1<<length):
                plain = [(a>>i)&1 for i in range(length)]
                enc = encode(rows,plain)
                answers = list(scalar_candidates(enc,q,length))
                assert all(v==plain for _,v in answers)
                assert [g for g,_ in answers] == (list(moduli(q)) if a<4 else [f])
    print("all scalar words at length 4/6/8",3*(16+64+256),"shared coefficients 0,1,2,3")


def tensor():
    q = 16
    ix = tuple(product(range(3),repeat=3))
    for f in list(moduli(q))[:2]:
        # Symmetric with T_iij = T_ijj. There is a nonzero all-distinct term.
        raw = [1 << sum(1<<i for i in set(key)) for key in ix]
        ranks = list(unit_rows(q,f,3))
        T = list(transform(raw,3,ranks))
        n = len(ranks)
        diag = T[::n*n+n+1]
        vals = [raw[0],raw[13],raw[26]]
        assert diag==encode(ranks,vals)
        assert list(scalar_candidates(diag,q,7))==[(f,vals+[0]*4)]
        for g in moduli(q):
            p = recover_tensor(T,list(unit_rows(q,g,7)),7)
            if f!=g:
                assert p is None
            else:
                assert all(v==(raw[ix.index(k)] if max(k)<3 else 0) for k,v in p.items())
        z,j,e = square_witness(diag,4)
        assert remainder(e,f)==0 and e and e.bit_length()<=7
        print("unit-mask tensor",len(T),"modulus",f,"pair",z,j,e)


def written():
    # Prior small exact-regular layout at Q=4. Check the literal probes on
    # its actual affine line, using both lifts rather than a giant echelon.
    q = 4
    b = q**6
    enc = list(code(q,7,1))
    cells = [x*y*z for x,y,z in product(enc,repeat=3)]
    ones = [j for j,v in enumerate(cells) if v]
    rows = [1<<i for i,a in enumerate(cells) if not a]
    rows.extend((1<<i)|(1<<j) for i,j in zip(ones,ones[1:]))
    core = TernaryLift(b,rows,1<<ones[0],0)
    layout = ExactRegular(core,field_triples(q))
    lifted = layout.lift(sum(1<<j for j in ones))
    assert lifted[layout.marker]==1
    def verified():
        for i,j,k in layout.rows():
            assert (lifted[i]^lifted[j]^lifted[k])==0
            yield i,j,k
    spec = dimensions(verified(),layout.marker,layout.size)
    assert spec==(q,layout.k,layout.fixed)
    forms = lifted.translate(bytes(2*i%256 for i in range(256)))
    bits = list(diagonal(forms,spec))
    assert bits==[2*u for u in unit_rows(q,7,1)]
    assert list(scalar_candidates(bits,q,1))==[(7,[2])]
    affine = [2*i for i in cells]
    vectors = ([0]*(q*q),enc)
    assert literal_cube_trial(affine,forms[layout.marker],q,vectors)==(0,1)
    affine[1]=2
    assert literal_cube_trial(affine,forms[layout.marker],q,vectors)==(0,)
    print("ordered check count, spec",layout.size,spec,"cube trials both then zero")


def shifts(p,f,triangle):
    """Reorder the free changes to hide all their evaluations at index 2."""
    seen = set()
    assigned = {}
    j = 0
    locs = []
    for seg in p.frees:
        for variable,row in seg:
            assert p.rows[row]==(-3,4,-variable)
            a,b = 2*(variable-1),2*p.n+7*row
            src = (a,a+1,b,b+1)
            while True:
                pos = tuple(j+i for i in (0,1,*triangle))
                j += 1
                if seen.isdisjoint(pos):
                    break
            assert max(pos)<p.L and len(set(pos))==4
            seen.update(pos)
            assert assigned.keys().isdisjoint(src)
            assigned.update(zip(src,pos,strict=True))
            locs.append(pos)
    assert len(assigned)==len(seen)
    # Complete the bijection by increasing rank in the two complements.
    assert len(assigned)==4*len(locs)
    m = p.m
    assert f.bit_length()==m+1
    def value(x,u):
        return xor(power(x,i,f) for i in u)
    assert all(value(2,u)==0 for u in locs)
    for x in range(3,1<<(m//2)):
        for u in locs[:8]:
            w = value(x,u)
            if w >= 1<<(m//2):
                t = value(square(x),u)
                eq = square(w)^t
                assert eq and remainder(eq,f)==0 and eq.bit_length()<=2*m-1
                print("length, f, swaps killing index 2, witness",p.L,f,len(locs),
                      x,u,w,t,eq)
                return
    raise AssertionError("probe failed")


def actual():
    for sign in [0,1]:
        for spread in (None,14):
            p = Demands(sign,spread=spread)
            assert next(moduli(1<<p.m))==16777243
            shifts(p,16777243,(37,90151))
        p = Injections(sign)
        assert next(moduli(1<<p.m))==67108891
        shifts(p,67108891,(115,861403))
        shifts(p,67108935,(10,106))


if __name__=='__main__':
    scalar()
    tensor()
    actual()
    written()
