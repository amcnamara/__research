"""All eight ternary corners, XOR versus anonymous mutually exclusive covers."""
from functools import reduce
from itertools import combinations, product
from operator import xor
from random import Random


def discover(columns, conflict):
    # Bit zero of every affine form is its constant. No name types here.
    blocks = []
    for size in range(2,8):
        for c in combinations(range(len(columns)),size):
            if reduce(xor,(columns[i] for i in c))==1 and all(
                    j in conflict[i] for i,j in combinations(c,2)):
                blocks.append(c)
    return blocks


def test():
    rng = Random(9294)
    checked = attacks = weak = 0
    for miss in product(range(2),repeat=3):
        labels = list(range(13))
        rng.shuffle(labels)
        edge = [set() for _ in labels]
        col = [0]*13
        def conflict(i,j):
            edge[i].add(j)
            edge[j].add(i)

        # True affine relaxation of one clause on three independent variables.
        records = [v for v in product(range(2),repeat=3) if v!=miss]
        for i,j in combinations(labels[6:],2):
            conflict(i,j)
        for i in range(3):
            conflict(labels[2*i],labels[2*i+1])
        for b,(v,r) in enumerate(zip(records,labels[6:],strict=True)):
            col[r] = 1<<(b+1) if b<6 else 127
            for i,z in enumerate(v):
                col[labels[2*i+z]] ^= col[r]
                conflict(r,labels[2*i+1-z])

        blocks = discover(col,edge)
        pairs = [c for c in blocks if len(c)==2]
        clique, = [c for c in blocks if len(c)==7]
        assert len(pairs)==3
        bad = []
        for guess in product(*pairs):
            covered = set.union(*(edge[i] for i in guess))
            if set(clique)<=covered:
                bad.append(frozenset(guess))
            checked += 1
        assert bad==[frozenset(labels[2*i+x] for i,x in enumerate(miss))]
        # Negative control: without the XOR certificate a subset of
        # six records covers a valid assignment, so a cover alone is unsafe.
        for t,v in enumerate(records):
            rest = [r for i,r in enumerate(labels[6:]) if i!=t]
            assert set(rest)<=set.union(*(edge[labels[2*i+x]] for i,x in enumerate(v)))
            assert reduce(xor,(col[r] for r in rest))!=1
            weak += 1
        matches = []
        for z in range(1<<7):
            if z.bit_count()%2==1 and all(
                    sum((z>>i&1)*all(v[j] for j in s) for i,v in enumerate(records))%2
                    == all(miss[j] for j in s)
                    for d in (1,2) for s in combinations(range(3),d)):
                matches.append(z)
        assert matches==[127]
        attacks += 1
    print("anonymous settings",checked,"seven odd attacks excluded",attacks,
          "unsafe incomplete covers",weak)


if __name__=="__main__":
    test()
