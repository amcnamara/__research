"""Exact local tensors, intermediate quotients, and direct terminal sign tests."""
from collections import Counter
from functools import reduce
from itertools import combinations, product

from check_protected_offsets_by_full_binary_prism_tensors import gate_space, Space
from exact_normalized_diagonals_by_three_block_marginals import marginals, shift
from reading_both_charges_from_normalized_diagonals_alone import (
    comparisons, zero_polarity, fixed_shift)
from read_one_integer_from_numbered_syndrome_rows import indices
from quotient_planes_in_anonymous_diagonal_forms import Quotient


def direct(rows):
    space = Space(*gate_space(rows),3)
    h = next(v for v in space.basis if (space.mu&v).bit_count()%2)
    dirs = [h]+[v^(h if (space.mu&v).bit_count()%2 else 0) for v in space.basis if v!=h]
    return [sum(1<<i for i,v in enumerate(dirs) if space(j,j,j)&v)
            for j in range(space.n)],len(dirs)


def canon(forms):
    basis = {}
    out = []
    for v in [1]+list(forms):
        value = 0
        while v:
            i = v.bit_length()
            if i not in basis:
                new = 1<<len(basis)
                basis[i] = v,new^value
                value = new
                break
            row,code = basis[i]
            v ^= row
            value ^= code
        out.append(value)
    return out[1:],len(basis)-1


def small():
    for rows,rank in [([(1,2,3)],6), ([(1,2,3),(-1,2,-4)],9),
                      ([(1,2,3),(-1,-2,3)],5), ([(1,2,3),(-1,2,3),(1,-2,3)],4),
                      (shift(3)[:6],19)]:
        vals,raw = direct(rows)
        forms,found = canon(vals)
        assert rank==found and canon(marginals(rows))==(forms,rank)
        n = max(abs(i) for r in rows for i in r)
        pairs = {tuple(sorted(t)) for r in rows for t in combinations(map(abs,r),2)}
        try:
            q = Quotient([tuple(indices(v)) for v in forms],tuple(indices(forms[1])))
        except AssertionError:
            assert rank<n+len(pairs)
        else:
            assert rank==n+q.rank and len(q.planes)==len(rows)
        print("rows",len(rows),"full basis",raw,"normalized",rank,"free",n+len(pairs))


def reduce_by(v,basis):
    for i in sorted(basis,reverse=True):
        if v>>i&1:
            v ^= basis[i]
    return v


def subspaces(generators):
    spaces = {():{}}
    for g in generators:
        for _,h in list(spaces.items()):
            for mask in range(1<<len(generators)):
                v = g
                for i,a in enumerate(generators):
                    if mask>>i&1:
                        v ^= a
                v = reduce_by(v,h)
                if not v:
                    continue
                p = v.bit_length()-1
                j = {i:(x^v if x>>p&1 else x) for i,x in h.items()}
                j[p] = v
                spaces[tuple(sorted(j.values()))] = j
    return spaces.values()


def histogram(forms):
    # Drop constants and, in the unpinned comparison, the literal control.
    counts = Counter(forms[2:])
    return sorted((a,counts[x^1]) for x,a in counts.items()
                  if x>=2 and 0<counts[x^1]<=a)


def signed_graphs():
    for q in (3,5):
        for k in (None,0,1):
            rows = shift(q,k)
            f,d = canon(marginals(rows))
            assert d==(3*q-2 if k is None else q-1)
            print("shift",q,k,"columns",len(f),"dimension",d,"distinct",len(set(f)),flush=True)
            n = max(abs(i) for r in rows for i in r)
            assert f[2*(2+2*q)-2:2*(2+2*q)+4]==[1,0]*3
            if k is not None:
                assert f[:2]==[1-k,k]
                for i in range(q):
                    assert f[2+2*i]==f[2+2*q+2*((i-k)%q)]
                if q==5:
                    assert fixed_shift(Counter(f))==k
                    assert histogram(f)==sorted(([(21,3)]*4+[(13,10)]*2+[(27,9)])
                        if k==0 else ([(21,3)]*3+[(24,6)]*2+[(8,5)]*4))
                else:
                    assert histogram(f)==[(14,3)]*3
                continue
            # All q times two legal assignments on the two controlled alphabets.
            words = []
            for control,x in product(range(2),range(q)):
                w = [control]
                for col in (x,(x-control)%q):
                    w.extend(int(i==col) for i in range(q))
                w.extend([0]*3)
                for col in (x,(x-control)%q):
                    w.extend(int(col<=i) for i in range(1,q-1) if q==5)
                assert len(w)==n
                assert all(any((a>0)==w[abs(a)-1] for a in r) for r in rows)
                words.append(w)
            # Each active comparison has one semantically empty off-diagonal.
            first = 2*n
            ghosts = [f[first+7*i+1] for i in range(q)]
            assert canon(ghosts[:-1])[1]==canon(ghosts)[1]==q-1
            assert 0==reduce(int.__xor__,ghosts)
            h = list(subspaces(ghosts[:-1]))
            assert len(h)==(5 if q==3 else 67)
            assert min(canon([reduce_by(a,basis) for a in f])[1] for basis in h)==2*q-1
            trials = 0
            for basis in h:
                projected = [reduce_by(a,basis) for a in f]
                count = Counter(projected)
                assert histogram(projected)==(
                    [(6,5)]*4+[(9,1)]*8+[(12,4)]*2 if q==5 else [(5,1)]*6)
                if q==5:
                    assert zero_polarity(count,projected[1])==projected[0]
                    for x,y,u,r in comparisons(count,projected[0]):
                        assert {x,y}=={projected[2*q+1],projected[4*q+1]}
                    assert not list(comparisons(count,projected[1]))
                trials += 1
            print("intermediate feature spaces",trials)


if __name__=="__main__":
    small()
    signed_graphs()
