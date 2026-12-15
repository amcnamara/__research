"""Raw word checks, the unresolved quadratic prefixes and growing controls."""
from choosing_a_square_line_by_successive_ternary_probes import (
    close, dimensions, reduce_affine,
)
from choosing_two_ternary_arcs_before_any_greedy_line_order import (
    prepare, greedy, first,
)
from forcing_both_lines_and_branching_on_one_ternary_arc import (
    ring, transformed, printed_rows, Random,
)
from reading_a_prescribed_arc_with_one_affine_four_terminal_piece import read


def fixture(k, side, seed):
    T = ring(k, side)
    return transformed(printed_rows(len(T)//3,T),Random(seed))


def order(n, i):
    r = Random(i)
    o = [2*j+r.randrange(2) for j in range(n)]
    r.shuffle(o)
    return o


def failure(A, seed, expected):
    # All listed factors come from the recovered public frames.
    o = order(len(A.D),5 if seed==37 else 2)
    bad,good = [],[]
    assert not greedy(A,preference=o,degree=2,log=bad)
    assert greedy(A,preference=o,degree=3,log=good)
    j = next(j for j,(a,b) in enumerate(zip(bad,good)) if a!=b)
    assert j+1==expected and good[j]==bad[j]^1
    q = bad[:j+1]
    n = reduce_affine(A.H[q]).shape[1]-1
    P = close(A.H,q,2)
    assert P and close(A.H,q,3) is None and close(A.H,q,4) is None
    print("first false",A.key,A.extra,q,n,dimensions(P,n,2),flush=True)


def compare(seed):
    C,K = fixture(4,4,seed)
    assert len(C)==2790 and read(C,K[4],[])
    for e,score in ((0,(57,60)),(10,(55,56) if seed==37 else (50,50)),
                    (30,(56,59) if seed==37 else (57,60))):
        A = prepare(C,K[4],[K[9*e+1]] if e else [])
        assert len(first(A.D))==16
        if e==10:
            failure(A,seed,21 if seed==37 else 23)
        if not e:
            for i in range(4):
                seq = list(range(i%2,len(A.H),2))[::1-2*(i//2)]
                assert A.search(2,[],order=seq)
        counts = [0,0]
        for i in range(60):
            o = order(len(A.D),i)
            before = A.search(2,[],order=o)
            if before and e:
                pin = A.extra[0]
                assert before[abs(pin)]==int(pin>0)
            counts[0] += int(bool(before))
            counts[1] += int(bool(greedy(A,degree=2,preference=o)))
        print("orders",seed,e,counts,flush=True)
        assert tuple(counts)==score
    # The two additional demands each extend but conflict jointly.
    # In normal coordinates a=2 forces e=0 at the first three cells.
    for pins in ([K[97]],[K[274]],[K[97],K[274]]):
        A = prepare(C,K[4],pins)
        if len(pins)==1:
            assert greedy(A)
        else:
            assert A and close(A.H,[],3) is None
            print("bad pair",K[4],pins,close(A.H,[],2) is None,flush=True)


def large(seed,k,side):
    C,K = fixture(k,side,seed)
    for e in [10,8*k-2]:
        for c in range(3):
            A = prepare(C,K[4],[K[e*9+3*c+1]])
            assert A and len(first(A.D))==side**2
            assert greedy(A,preference=order(len(A.D),seed+c))
    # All exterior links outside the cut grid can be requested together.
    W = greedy(prepare(C,K[4]))
    pins = []
    for e in range(8*k-2):
        keys = [K[e*9+3*c+1] for c in range(3)]
        pin, = [key for key in keys if W[abs(key)]==int(key>0)]
        pins.append(pin)
    assert greedy(prepare(C,K[4],pins))
    print("public",k,side,seed,len(C),K[4],len(pins),flush=True)


if __name__=="__main__":
    assert __debug__
    for seed in (37,38):
        compare(seed)
        for side in (4,5,8):
            large(seed,4,side)
