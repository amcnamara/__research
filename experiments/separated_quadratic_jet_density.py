"""Checks for simultaneous typed snapshots and affine high/low flag conditioning."""
from itertools import combinations,product
from random import Random
from first_jet_density import dot,rank
from joint_quadratic_envelope import fuser
from typed_jet_density import reducer


def packet(l,v,n,supp):
    cols = [v if n+i in supp else l for i in range(9)]
    return fuser([fuser(cols[i:i+3],(1,2)) for i in range(0,9,3)],(1,3))


def decoder():
    rng = Random(882)
    tests = 0
    for l,v in ((a,b) for a in (1,2,3) for b in (1,2,3) if b!=a):
        # One type repeated on 36 packet coordinates and two retained coordinates.
        for _ in range(16):
            coeff = [[rng.randrange(2) for k in range(3)] for h in range(4)]
            out = set()
            for j in range(3):
                for supp in combinations(range(40),j):
                    core = sum(1<<(i-38) for i in supp if i>=38)
                    degree = sum(i<38 for i in supp)
                    if not coeff[core][degree]:
                        continue
                    tags = [packet(l,v,s,supp) for s in range(0,36,9)]
                    if all(tags):
                        out ^= {tuple(i for i in supp if i>=36)}
            expected = {ss for j in range(3) for ss in combinations(range(36,40),j)
                        if coeff[sum(1<<(i-38) for i in ss if i>=38)][sum(i<38 for i in ss)]}
            assert out == expected
            tests += 1
    return tests


def affine():
    rng = Random(875)
    cases = 0
    for n in range(2,8):
        for _ in range(55):
            M = [rng.randrange(1<<n) for i in range(n)]
            C = [[rng.randrange(1<<n) for i in range(rng.randrange(4))] for j in range(2)]
            shifts = [rng.randrange(1<<n),rng.randrange(1<<n)]
            spaces = [[v^t for v in range(1<<n) if all(not dot(v,row) for row in rows)]
                      for t,rows in zip(shifts,C)]
            image = [sum(dot(row,x)<<i for i,row in enumerate(M)) for x in spaces[0]]
            signed = sum((-1)**dot(x,y) for x,y in product(image,spaces[1]))
            lower = max(0,rank(M)-sum(map(rank,C)))
            assert abs(signed)*(1<<lower) <= len(spaces[0])*len(spaces[1])
            cases += 1
    return cases


def conditional_pairings():
    rng = Random(332)
    tests = 0
    for n in range(3,8):
        for _ in range(75):
            vectors = [rng.randrange(1<<n) for i in range(min(n,4))]
            if rank(vectors) != len(vectors):
                continue
            first = vectors[:1]; rest = vectors[1:]
            for needed in (0,1):
                counts = [0] * (1 << len(rest))
                for x in range(1<<n):
                    if dot(x,first[0]) == needed:
                        counts[sum(dot(x,v)<<j for j,v in enumerate(rest))] += 1
                assert len(set(counts)) == 1 and counts[0]
            tests += 1
    return tests


if __name__ == '__main__':
    print(f'{decoder()} exact four-packet quadratic snapshots, {affine()} affine-slice rank bounds, '
          f'{conditional_pairings()} uniform residual-pairing checks passed')
