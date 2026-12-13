"""Two genuine service permutations with one or two alternative covers."""
from itertools import product
from random import Random

from linear_positive_triples_on_a_programmable_prism import Split
from packed_numbered_prism_three_cycle_inputs import PackedReader,emit,repair
from receiving_colored_prism_joins_from_numbered_measurements import ReceivedJoin
from shared_color_completions_at_the_prism_marker import SharedColorTable
from switching_a_forced_matching_in_the_three_color_prism_marker import either_arm


def instance(two):
    # Zero-based trials 140 and 7058 on the four-site stream, seed 504133.
    if two:
        y = 0,0,2,3,1,1,2,0,2,1,3,3
        z = 0,2,0,1,3,1,2,2,0,3,3,1
    else:
        y = 3,1,1,0,2,2,2,0,0,1,3,3
        z = 1,2,1,2,3,0,3,0,3,0,2,1
    x = tuple(j//3 for j in range(12))
    table = tuple(zip(x,y,z))
    rows = [tuple(j+1 for r in (0,1,2) for j in range(r,12,3) if col[j]==v)
            for col in (x,y,z) for v in range(4)]
    return Split(rows,inverted=two,by_color=True).program,table


def selections(triples):
    for slots in product(range(3),repeat=len(triples)//3):
        w = frozenset(3*i+s for i,s in enumerate(slots))
        if all(len({triples[j][k] for j in w})==len(w) for k in range(3)):
            yield w


def run(two,decorated):
    program,table = instance(two)
    printed,pins,obs,tap = emit(program,decorated,56137)
    reader = PackedReader(printed)
    model = ReceivedJoin(reader,pins,obs,tap)
    s = either_arm(model.triples,model.marker)
    assert s.triples==table and s.marker==1-int(two) and model.inverted==two
    old = list(selections(table))
    marked = [w for w in old if s.marker in w]
    images = [s.transport(w,k) for w in marked for k in range(len(s.switches))]
    assert len(images)==(2 if not two else 6)==len(set(images))
    assert all(w in old and s.marker not in w for w in images)
    counts = len(old)-len(marked),len(marked)
    assert counts==((6,3) if two else (3,2))
    assert SharedColorTable(table,s.marker).counts()==counts
    assert model.floor_counts(counts)==tuple(x*model.unit*model.fiber.lift_count
                                            for x in (counts[::-1] if two else counts))
    coin = s.coin(model)
    l,u = model.interval(counts)
    assert max(u-coin.probability(),coin.probability()-l)<=coin.error<1/4
    rng = Random(36100)
    print("two,decorated,N,rows,tap,counts",two,decorated,reader.n,len(printed),tap,counts,
          "probability,margin",float(coin.probability()),float(1-4*coin.error),s.stats,flush=True)
    repeat = 2*reader.n+31
    pivots = reader.n*(6+7*repeat)//2
    checks = [marked[0]]+images[:len(s.switches)]
    for w in checks:
        named = model.lift(w,rng)
        charges = []
        for word in (named,repair(reader,model,named)):
            cost,bits = reader.native.complete(word)
            actual = int(bits[tap[0]]^bits[tap[1]])
            assert actual==((s.marker in w)^two)
            assert all(bits[i]==b for i,b in pins.items())
            assert all(bits[i]^bits[j]==b for (i,j),b in obs)
            one,large = reader.native.prices(bits,repeat)
            assert one==cost
            charges.append((one,large))
        assert 16*charges[1][1]<45*pivots
        print("   XOR, costs, cutoff times 16",actual,charges,45*pivots,flush=True)


if __name__=="__main__":
    for decorated in (False,True):
        for two in (False,True):
            run(two,decorated)
