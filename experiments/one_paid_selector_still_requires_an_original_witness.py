"""One paid selector, with a public spanning list, can still carry 3-SAT."""
from itertools import product

from compatible_selector_arms_on_hidden_cubic_maps import Omission
from dependent_parity_squares_around_one_clause import (
    close, constant_section, lifted, raw, read_paths, safe, sample, verify_pins,
)


def charge(r,cnf):
    # New bits 1+2i and 2+2i both complement each other.
    # A negative literal on bit 1+2i+b fails on old value b.
    clauses = [[(1+2*i+b,1) for i,b in c] for c in cnf]
    for i in range(r):
        for b,s in product((0,1),repeat=2):
            clauses.append([(0,s),(1+2*i,b),(2+2*i,b)])
    return 1+2*r,clauses


def supplied(t,offset,ports,m):
    # For a genuine input, even this particular choice can be given for free.
    drop = {1 << (offset+i):0 for i in range(1,ports)}
    drop.update({4 << (offset+3*ports+3*j):1 for j in range(m)})
    assert set(t.choices)-set(drop)=={1 << offset} and t.independent(drop.items())
    # Check physical ranks directly, not just the linear matroid test.
    rows = [raw.multiply(t.n,2*i+1-b,p) for i,ab in t.system.items()
            for b,arm in enumerate(ab) if drop.get(i)!=b for p in arm]
    assert len(raw.Span(rows).basis)==t.rank==9*m
    return drop


def first_two(ports,C):
    return [w for w in range(1<<ports) if all(
            any((w>>i)&1!=b for i,b in c[:2]) for c in C)]


def check():
    for k in [7,8]:
        n,H,B = lifted(3,sample(k),0)
        t = Omission(n,H)
        best = t.best()
        log = {}
        assert len(best)==len(t.choices)-1
        ans,w = t.complete(best,1,log)
        print("old",k,ans,w,log["both"],log["cases"])
        assert ans==("YES" if k==7 else "OPEN")
        ports,C = charge(3, sample(k))
        assert not first_two(ports,C)
        n,H,B = lifted(ports,C,2)
        t = Omission(n,H)
        drop = supplied(t,2,ports,len(C))
        assert not safe.unavoidable(n,t.system) and not raw.unsplit(n,t.system).basis
        assert all(c.bit_count()==3 and (c&B).bit_count()==1 for c in raw.parts(t.system))
        assert constant_section(n,H) is None
        report = {}
        ans,w = t.complete(drop,1,report)
        actual,x,cases = read_paths(n,H)
        assert actual==("YES" if k==7 else "NO")
        assert ans in ("OPEN",actual)
        for old in range(8):
            for guard in [0,1]:
                p = guard
                for i in range(3):
                    p |= 1 << (1+2*i+((old>>i)&1))
                assert all(any((p>>i)&1!=b for i,b in c) for c in C)==(old>=k)
        print("charged",k,n,len(C),t.rank,len(drop),ans,w,report["both"],
              report["cases"],actual,x,cases,flush=True)
        if k==8:
            assert len(H)==480 and close(n,H)[0]==set(H)
            print("all pins",verify_pins(n,H),flush=True)


if __name__=="__main__":
    check()
