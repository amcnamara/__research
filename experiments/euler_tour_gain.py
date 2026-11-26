"""Compare direct binary flows to every oriented Euler tour on small graphs."""
from random import Random


def add(a, b, sign=1):
    return tuple((x + sign*y) % 4 for x,y in zip(a,b))


def main():
    rng = Random(1711)
    tours = masks = 0
    for trial in range(104):
        n = 1 + trial % 5
        vertices = list(range(n))*2
        rng.shuffle(vertices)
        arcs = list(zip(vertices, vertices[1:]+vertices[:1]))
        k = 1 + trial % 3
        labels = [tuple(rng.randrange(2) for _ in range(k)) for _ in arcs]
        full = (1<<len(arcs))-1
        zero = (0,)*k
        total = zero
        for label in labels:
            total = add(total, label)
        feasible = set()
        for mask in range(full+1):
            net = [0]*n
            b = zero
            for e,(i,j) in enumerate(arcs):
                if mask >> e & 1:
                    net[i] += 1
                    net[j] -= 1
                    b = tuple(x^y for x,y in zip(b,labels[e]))
            if not any(net):
                feasible.add(tuple((x-2*y)%4 for x,y in zip(total,b)))
            masks += 1
        gains = set()
        def walk(v, remaining, gain):
            nonlocal tours
            if remaining == 0:
                assert v == 0
                gains.add(gain)
                tours += 1
            for e,(i,j) in enumerate(arcs):
                if not remaining >> e & 1:
                    continue
                rest = remaining ^ (1<<e)
                if i == v:
                    walk(j,rest,add(gain,labels[e]))
                if j == v:
                    walk(i,rest,add(gain,labels[e],-1))
        walk(0,full,zero)
        assert gains == feasible
    print(f"104 Eulerian tour graphs, {masks} binary masks, {tours} oriented Euler tours.")


if __name__ == '__main__':
    main()
