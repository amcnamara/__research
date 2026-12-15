"""Check a true and a false physical request on each complete public file."""
from hashlib import sha256
from struct import pack

from check_dependent_parity_squares_on_mixed_quadratic_rows import wire
from dependent_parity_squares_around_one_clause import lifted,sample,raw
from one_paid_selector_still_requires_an_original_witness import charge
from reading_triangle_components_before_a_physical_pin import (
    emit,observe,requested,value,
)


def inverse():
    # Physical site 5+r is the XOR of all r old source bits and a constant.
    for r in [3,8,29,512]:
        expr = set()
        for i in range(1,6+r):
            predecessors = wire(i)-{i}
            assert predecessors <= {0,i-1}
            expr = ({i} ^ (expr if i>1 else set()) ^ (predecessors & {0}))
        assert expr-{0,1,2,3,4,5}==set(range(6,6+r))
        print("inverse",r,"offset",int(0 in expr))


def common():
    # Compare the specialized reader to the general full-polar reader
    # on small genuine files. Verify the complete active sets under
    # all eight possible signed corners.
    n = 5
    for v in range(8):
        H = [(28,v<<2)]
        N,rows,labels,p = emit(n,H,2,197*v+211)
        polys = []
        for row in rows:
            f = 0
            for h in row:
                i,j = divmod(h,N+1)
                if i:
                    f ^= raw.multiply(N,1<<i,1<<j)
                else:
                    f ^= 1<<j
            polys.append(f)
        chart = raw.recover(N,polys)
        obs = observe(N,rows)
        assert p==obs.marker
        assert all(len(raw.corner_list(t))==1 for t in raw.presentations(chart))
        support = []
        for w in range(1<<n):
            y = obs.lift(w)
            out = sum(b<<i for i,b in enumerate(y[1:]))
            fail = sum(value(N,y,row) for row in rows)
            assert bool(fail)==bool(raw.values(polys,raw.point(N,out)))
            prev = sum(y[j]<<k for k,j in enumerate(labels))
            assert fail == (prev>>2==v)
            if not fail:
                support.append(prev)
        assert len(support)==28
    print("full chart",N,len(rows),8*32)


def report():
    for omitted in [7,6]:
        clauses = sample(8)
        del clauses[omitted]
        ports,C = charge(3,clauses)
        n,H,B = lifted(ports,C)
        N,rows,labels,p = emit(n,H,3,71591)
        assert (n,N,len(rows),p)==(80,742683,828002,100138)
        digest = sha256()
        for row in rows:
            digest.update(pack("<I"+"Q"*len(row),len(row),*row))
        print("input",omitted,N,len(rows),sum(map(len,rows)),digest.hexdigest(),flush=True)
        for b in [0,1]:
            # Only the dimensions, rows and requested physical pin enter.
            verdict,word,tried = requested(N,rows,p,b)
            assert verdict==("YES" if b==1-(omitted&1) else "NO")
            if word is not None:
                old = sum(word[j]<<k for k,j in enumerate(labels))
                assert all(old&m!=z for m,z in H)
            print(p,b,verdict,tried,sha256(word[1:]).hexdigest() if word else "-",flush=True)
        del rows


if __name__=="__main__":
    inverse()
    common()
    report()
