"""Name an external arc by any one of its signed literals. Try all three."""
from closing_the_ternary_series_with_the_original_square_names import (
    MISS, Paths, Random, Trial, close, printed_rows, series, single, transformed,
)


def choose(C, marker):
    initial = Trial(C, marker)
    G = next(p for _, _, p in initial.E if initial.req in p.values())
    hits = {}
    work = {}
    for j in G.values():
        c = initial.M.source.cores[j]
        r, m = initial.M.local[j]
        key = c.sites[r.bit_length()-1] * (-1 if r & m else 1)
        T = Trial(C, key)
        B = Paths(T.H,T.unfixed).H
        if close(B,[],3) is None:
            raise ValueError("already excluded")
        for i in range(len(B)//2):
            if single(B,i):
                work[key] = i+1
                break
        else:
            W = T.search(3,[],True)
            if not W:
                return None
            hits[key] = W
    return hits,work


if __name__ == "__main__":
    assert __debug__
    for k in (1,2,3,8):
        T = series(MISS,k)
        for seed in (37,38):
            C,K = transformed(printed_rows(len(T)//3,T), Random(seed))
            hits,work = choose(C,K[100])
            assert set(hits)=={K[106]} and set(work)=={K[100],K[103]}
            print(len(C),seed,K[106],work,flush=True)
