"""Check private mixed pivots, projected exchange, and labelled joins."""
from itertools import product
from random import Random


def exchange(relation):
    if not relation:
        return True
    if len({x.bit_count()%2 for x in relation}) != 1:
        return False
    for x in relation:
        for y in relation:
            bits = [1 << i for i in range((x^y).bit_length()) if (x^y) >> i & 1]
            for a in bits:
                if not any(b != a and (x^a^b) in relation for b in bits):
                    return False
    return True


def label(word, labels):
    value = 0
    for i, a in enumerate(labels):
        if word >> i & 1:
            value ^= a
    return value


def cubic_matchings(n, edges):
    def match(remaining):
        if not remaining:
            return 1
        first = min(remaining)
        return sum(match(remaining - {i,j}) for i,j in edges
                   if first in (i,j) and i in remaining and j in remaining)
    return match(set(range(n)))


def main():
    for l1,l2,l3 in product((0,1),repeat=3):
        private = [p for p in (0,1) if (p or l1 or l2) and (p or l1 or l3)
                   and ((not p) or l2 or l3)]
        assert bool(private) == bool(l1 or l2 or l3)
    rng = Random(45)
    trials = queries = nonempty = 0
    for _ in range(320):
        local = []
        for _ in range(3):
            parity = rng.randrange(2)
            r = {i for i in range(8) if i.bit_count()%2 == parity and rng.randrange(4)}
            assert exchange(r)
            local.append(r)
        positions = list(range(9))
        rng.shuffle(positions)
        wires = [(positions[2*j],positions[2*j+1],rng.randrange(2))
                 for j in range(rng.randrange(5))]
        used = {i for a,b,_ in wires for i in (a,b)}
        free = sorted(set(positions)-used)
        def project(x):
            return sum(((x >> i)&1)<<j for j,i in enumerate(free))
        feasible = [x for x in range(512)
                    if all(((x>>(3*j))&7) in r for j,r in enumerate(local))
                    and all(((x>>a)^(x>>b))&1 == p for a,b,p in wires)]
        output = {project(x) for x in feasible}
        assert exchange(output)
        nonempty += bool(output)
        weights = [rng.randrange(8) for _ in free]
        classes = sorted(set(weights))
        patterns = {sum((sum((x>>j)&1 for j,w in enumerate(weights) if w==a) % 2)<<i
                        for i,a in enumerate(classes)) for x in output}
        assert {label(x,weights) for x in output} == {label(p,classes) for p in patterns}
        for b in range(8):
            assert any(label(project(x),weights)==b for x in feasible) == any(
                label(p,classes)==b for p in patterns)
            queries += 1
        trials += 1
    k4 = [(i,j) for i in range(4) for j in range(i)]
    assert cubic_matchings(4,k4) == 3
    edges = []
    for base in (0,5,10):
        edges.extend((base+i,base+j) for i,j in k4 if (i,j)!=(1,0))
        edges += [(base,base+4),(base+1,base+4),(base+4,15)]
    assert cubic_matchings(16,edges) == 0
    assert not exchange({0,7}) and not exchange(set(range(1,8)))
    print(f"8 mixed clause inputs, {trials} joined relations ({nonempty} nonempty), "
          f"{queries} joint readout checks, cubic yes/no pair.")


if __name__ == '__main__':
    main()
