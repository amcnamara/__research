"""Independent universal-site pivot audit using direct local coordinate changes."""
from itertools import combinations
from random import Random


def apply(columns,x):
    value = 0
    for i,c in enumerate(columns):
        if x >> i & 1:
            value ^= c
    return value


def drop(x,i):
    return (x & ((1 << i)-1)) | ((x >> (i+1)) << i)


def aggregate_pairs(A,labels):
    image = [apply(A,x) for x in range(1 << len(A))]
    label = [apply(labels,x) for x in range(len(image))]
    return {label[u] | (label[v] << 3) for u,au in enumerate(image)
            for v,av in enumerate(image) if u & av == v & au}


def chart(A,labels,v,w,op):
    n = len(A)
    new_cols = [None]*(n-1)
    new_labels = [None]*(n-1)
    probes = 0
    for x in range(1 << n):
        y = apply(A,x)
        X,Y = x,y
        if op == 'Y':
            X ^= (y & (1 << v))
            Y ^= x & A[v]
        if op == 'X':
            change = (x^y) & ((1 << v)|(1 << w))
            X ^= change
            Y ^= change
        if X >> v & 1:
            continue
        X,Y = drop(X,v),drop(Y,v)
        if X.bit_count()==1:
            i = X.bit_length()-1
            assert new_cols[i] is None
            new_cols[i] = Y
            new_labels[i] = apply(labels,x)
        probes += 1
    assert probes == 1 << (n-1)
    return new_cols,new_labels


def case(rng,labels):
    n = len(labels)
    A = [0]*n
    v,w = 0,1
    for i,j in combinations(range(n),2):
        hit = bool(labels[j]) if i==v else rng.randrange(2)
        if hit:
            A[i] |= 1 << j
            A[j] |= 1 << i
    ground = aggregate_pairs(A,labels)
    merged = set()
    for op in ('Z','Y','X'):
        G,L = chart(A,labels,v,w,op)
        predicted = []
        for i,z in enumerate(labels):
            if i==v:
                continue
            if op=='Y' and z:
                z ^= labels[v]
            if op=='X':
                z = (labels[v] if i==w else z ^ (labels[v] if A[w] >> i & 1 else 0)
                     ^ (labels[w] if A[v] >> i & 1 else 0))
            predicted.append(z)
        assert predicted == L
        if labels[v]==7:
            def count(types):
                return len({min(z,z^7) for z in types}-{0})
            if op=='X':
                assert count(L) == count(labels)-1
            else:
                assert 7 not in L
        elif op=='X':
            assert set(L) <= {0,2,3,5,6,7}
        merged |= aggregate_pairs(G,L)
    assert ground == merged
    return len(ground)


def check():
    cases = outputs = exceptional = subsets = 0
    rng = Random(9503)
    for mask in range(1,64):
        types = [i+1 for i in range(6) if mask >> i & 1]
        for w in types:
            # All nonzero quotient classes are retained except exactly the one
            # whose class is translated to zero.
            q = {min(z,z^7) for z in types}
            qnew = {min(z^w,z^w^7) for z in types}-{0}
            assert len(qnew)==len(q)-1
            subsets += 1
        for _ in range(3):
            rng.shuffle(types)
            labels = [7]+types+[rng.choice(types+[0]) for _ in range(max(0,6-len(types)-1))]
            outputs += case(rng,labels)
            cases += 1
    for _ in range(48):
        labels = [5,1,2,3] + [rng.choice([0,1,2,3]) for _ in range(3)]
        outputs += case(rng,labels)
        exceptional += 1
    return subsets,cases,exceptional,outputs


if __name__ == '__main__':
    print('type/pivot choices, universal charts, exceptional charts, aggregate pairs',check())
