"""Direct ternary checks, rank, distance and logical sign queries for the sparse transfer."""

from collections import Counter
from itertools import product
from random import Random

from check_protected_offsets_by_full_binary_prism_tensors import Space
from reading_a_forced_bit_in_the_phase_of_an_affine_sat_file import linear_basis, span
from tagged_rings_for_exact_affine_prism_switches import parity, sites
from three_sparse_checks_for_affine_prism_disclosure import TernaryLift


def orthogonal(n, pairs):
    """Systematic checks for the linear span, followed by the sum of pivot values."""
    fixed = sum(1<<i for i,_ in pairs)
    assert all((w & fixed) == 1<<p for p,w in pairs)
    h = [(1<<j) | sum(1<<p for p,w in pairs if (w>>j)&1)
         for j in range(n) if not (fixed>>j)&1]
    if fixed:
        h.append(fixed)
    return tuple(h)


def cubic(allowed):
    # Each of the three modes has equal sums on the two blocks. Drop coordinate
    # b0, determined by a0+a1+b1. Then use all eight binary linear forms.
    blocks = [(0,1),(2,3)]
    s = Space(blocks,lambda i,j: i<2<=j and (i,j-2) not in allowed,3)
    assert len(s.basis) == len(allowed)
    basis = []
    for a,b in allowed:
        labels = (a,2+b)
        raw = sum(site for subset,site in s.units.items() if set(subset) <= set(labels))
        assert all(parity(t & raw)==parity(u & raw) for t,u in s.fibers)
        low = 1<<a
        high = (7,4)[b]
        pivot = 64*low + 8*low + high
        v = low | (4*b)
        active = [x for x in range(8) if parity(v & x)]
        word = sum(1<<(64*i+8*j+k) for i,j,k in product(active,repeat=3))
        assert word.bit_count()==64
        basis.append((pivot,word))
    h = orthogonal(512,basis)
    y = 1<<(2*64+2*8+2)
    return h,y,[w for _,w in basis]


def check_rows(compiler, words, zero, check_rank=False):
    costs = []
    for regular in (False,True):
        layout = compiler.regular if regular else compiler.sparse
        lift = compiler.regular_word if regular else compiler.sparse_word
        degree = layout.degrees
        assert max(degree)<=3 and max(map(len,layout.rows))<=3
        if regular:
            assert set(degree)=={3} and len(layout.rows)==layout.size
            assert set(map(len,layout.rows))=={3}
            assert layout.size == 28*layout.t
        else:
            assert layout.size == 8*layout.t
        if check_rank:
            # Determine the dimension afresh from all printed rows, with no copy elimination.
            actual = linear_basis(sum(1<<j for j in row) for row in layout.rows)
            nullity = len(zero).bit_length()-1
            if regular:
                groups = (2*len(compiler.core)+compiler.unpadded
                          -sum(map(len,compiler.core)))
                left = layout.size-2*compiler.unpadded-5*groups
                nullity += groups+2*(left%3==0)
            assert len(actual)==layout.size-nullity
        record = {}
        for ker, group in ((True,zero),(False,words)):
            for w in group:
                z = lift(w)
                assert len(z)==layout.size
                s = layout.syndrome(z)
                assert s == (() if ker else layout.ones)
                y = parity(compiler.offset & w)
                assert z[layout.marker] == y
                raw = w.bit_count()*compiler.rep
                weight = sum(z)
                mult = 2 if regular else 1
                assert mult*raw <= weight <= mult*(raw+compiler.aux)
                if w.bit_count() <= compiler.size//8:
                    assert weight <= layout.t
                record[w] = weight
        odd = [record[w] for w in zero if parity(compiler.offset & w)]
        costs.append((layout.size,layout.t,min(odd,default=None),record))
    return costs


def test_cubic():
    counts = Counter()
    printed = Counter()
    for mask in range(1,16):
        allowed = [divmod(i,2) for i in sites(mask)]
        h,y,basis = cubic(allowed)
        # Change the spelling of y by checks with zero requested RHS.
        y ^= h[0]^h[2]^h[3]
        comp = TernaryLift(512,h,y,1<<(len(h)-1))
        allwords = span(basis)
        zero = [x for x in allwords if not parity(x & h[-1])]
        ones = [x for x in allwords if parity(x & h[-1])]
        assert all(parity(x&y)==a for x,(a,b) in zip(basis,allowed))
        status = "flexible" if len({a for a,b in allowed})==2 else "forced"
        counts[status] += 1
        for n,t,odd,costs in check_rows(comp,ones,zero):
            printed[n//t] += n
            counts["lifted"] += len(costs)
            if status=="flexible":
                assert 0 < odd <= 2*t
            else:
                assert odd is None
            if mask==15:
                print("Full table. Denominator, copies, helper wires, total, delay, odd minimum",
                      n//t,comp.rep,comp.aux,n,t,odd,flush=True)
    assert counts==Counter(forced=6,flexible=9,lifted=160)
    print("Cubic two-block controls",dict(counts),"columns per layout",dict(printed),flush=True)


def test_nontrivial():
    # A phase with two real words and a heavier opposite answer. All three
    # satisfy the linear syndrome equations. The odd kernel minimum is 18.
    values = [(0,255),(8,255<<8),(16,1023<<16)]
    h = list(orthogonal(64,values))
    h[0] ^= h[1]^h[2]^h[3]^h[4]
    # Keep the last row separate when mixing the zero checks.
    sigma = 1<<(len(h)-1)
    zero = [w for w in span([x for _,x in values]) if not parity(w&h[-1])]
    words = [w for w in span([x for _,x in values]) if parity(w&h[-1])]
    for target in (0,1):
        y = 1<<16 ^ h[0] ^ (target*h[-1])
        assert min(z.bit_count() for z in zero if parity(y&z)) == 18
        assert all(parity(y&w)==target for w in words if w.bit_count()<=8)
        comp = TernaryLift(64,tuple(h),y,sigma)
        for n,t,odd,costs in check_rows(comp,words,zero,True):
            short = next(x for x in zero if x and not parity(y&x))
            assert 0 < costs[short] <= 2*t < odd
            actual = [costs[z] for _,z in values]
            assert max(actual[:2]) <= t < actual[2]
            print("Protected target, size, t, actual words, even and odd minimum",
                  target,n,t,actual,costs[short],odd,flush=True)


def test_published_signs():
    # A file of either class on all logical comparison fields of the sparse
    # matrix. Changing class flips just the marked sign. Query masks with the
    # same syndrome must give the same character after idle correction.
    comp = TernaryLift(8,(5,6,24,48,96,192),7,1)
    rng = Random(1729)
    steps = 0
    for reg in (False,True):
        m = comp.regular if reg else comp.sparse
        lift = comp.regular_word if reg else comp.sparse_word
        # A=1, B=0, C=0 is a short representative of the specified syndrome.
        z = lift(1)
        assert m.syndrome(z)==m.ones and sum(z)<=m.t
        # The three-bit repetition code is the first component. Any odd
        # kernel vector touches all three repeated coordinates in that component.
        odd_bound = 3*comp.rep*(2 if reg else 1)
        assert odd_bound>2*m.t
        assert (sum(lift(7)) >= odd_bound and not m.syndrome(lift(7))
                and lift(7)[m.marker])
        for _ in range(16):
            seed = [rng.randrange(2) for _ in m.rows]
            w = bytearray(m.size)
            for bit,row in zip(seed,m.rows):
                if bit:
                    for j in row:
                        w[j] ^= 1
            for h in (0,1):
                w[m.marker] ^= h
                phase = sum(a*b for a,b in zip(w,z)) % 2
                assert phase == (h ^ (sum(seed[i] for i in m.ones)&1))
                steps += sum(z)
    print("Two classes and both layouts, queried sign incidences",steps)


if __name__ == "__main__":
    test_published_signs()
    test_nontrivial()
    test_cubic()
