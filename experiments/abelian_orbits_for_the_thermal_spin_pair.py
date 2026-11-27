"""Small exact orbit, character, and terminal-flux controls."""

from collections import Counter
from fractions import Fraction


def control(n,edges):
    edge_count = len(edges)
    all_edges = (1<<edge_count)-1
    words = list(range(1<<n))
    cut = {x:sum((((x>>i)^(x>>j)) & 1)<<k for k,(i,j) in enumerate(edges)) for x in words}
    weight = {x:1<<cut[x].bit_count() for x in words}
    orbits = Counter()
    multiplicities = Counter()
    for x in words:
        orbits[x] = len({z & cut[x] for z in range(1<<edge_count)})
        for y in range(1<<edge_count):
            multiplicities[x,y & (all_edges ^ cut[x])] += 1
    assert orbits == weight
    for x in words:
        for s in range(1<<edge_count):
            assert multiplicities[x,s] == (0 if s & cut[x] else weight[x])
    def product(x):
        return (-1)**((x ^ (x>>(n-1))) & 1)
    flux = Counter()
    for x in words:
        h = 0
        avg = 0
        for A in range(1<<edge_count):
            if A & ~cut[x]:
                continue
            compatible = [v for v in words if A & ~cut[v]==0]
            moment = Fraction(sum(map(product,compatible)),len(compatible))
            h += abs(moment)
            avg += moment
        assert avg == product(x)*h
        flux[product(x)] += weight[x]-h
    assert flux[1] == flux[-1] and flux[1]>0
    plus = sum(w for x,w in weight.items() if product(x)==1)
    minus = sum(weight.values())-plus
    dp,dm = Fraction(flux[1],plus),Fraction(flux[-1],minus)
    assert (dm-dp)/(dm+dp) == Fraction(plus-minus,plus+minus)
    return len(words)*(1<<edge_count)


if __name__ == '__main__':
    cycle = [(0,1),(1,2),(2,3),(3,0)]
    total = sum((control(4,cycle),control(4,cycle+[(0,2)]),control(5,cycle+[(3,4),(1,4)])))
    print(f"{total} character bins, three orbit histograms, and both stationary orientation "
          "fluxes agreed exactly.")
