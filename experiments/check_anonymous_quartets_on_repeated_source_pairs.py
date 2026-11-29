"""Full-link propagation, chart multiplicity, and literal loss on dense anonymous lifts."""

from collections import Counter
from itertools import combinations,product
from math import factorial
from random import Random

from anonymous_quartets_on_repeated_source_pairs import AnonymousQuartets
from check_four_lift_pair_propagation import canonical,valid_partition
from check_matching_errors_in_four_lift_quartets import native_scores
from check_partial_intercepts_on_four_lifts import literal_counts
from four_lift_pair_propagation import fiber_charts


def signed_fixture(outer_bits,inner_bits,copies,seed):
    outer,inner = 1<<outer_bits,1<<inner_bits
    group = list(product(range(outer),range(inner),range(2)))
    numbered = list(range(1,1+3*copies*len(group)))
    rng = Random(seed)
    rng.shuffle(numbered)
    names = dict(zip(product(range(3),group,range(copies)),numbered,strict=True))
    rows = []
    for a,b in product(group,repeat=2):
        u,x,s = a
        v,y,t = b
        for z in range(inner):
            twist = ((x&y)^(x&z)^(y&z)).bit_count()%2
            c = (u^v,z,s^t^twist)
            for p,q,r in product(range(copies),repeat=3):
                rows.append((names[0,a,p],names[1,b,q],names[2,c,r]))
    rng.shuffle(rows)
    planted = {name:rng.randrange(2) for name in numbered}
    used = set()
    signed = []
    for row in rows:
        wrong = used.isdisjoint(row) and rng.randrange(5)==0
        if wrong:
            used.update(row)
        pattern = rng.choice((0,3,5,6) if wrong else (1,2,4,7))
        clause = [v if planted[v]==(pattern>>j&1) else -v for j,v in enumerate(row)]
        rng.shuffle(clause)
        signed.append(tuple(clause))
    assert used
    return signed,names


def expected_partitions(names,d,k,b):
    vertices = list(product(range(1<<d),range(1<<k),range(2)))
    rep = {(j,v):min(names[j,v,i] for i in range(b)) for j,v in product(range(3),vertices)}
    shifts = [(0,0,1),*((h,g,t) for h,g,t in product(range(1,1<<d),range(1<<k),range(2))
                         if g.bit_count()%2==0)]
    result = set()
    for h,g,t in shifts:
        image = {}
        for (j,(u,x,s)),name in rep.items():
            image[name] = rep[j,(u^h,x^g,s^(g&x).bit_count()%2^t)]
        assert all(image[x]!=x and image[image[x]]==x for x in image)
        result.add(canonical((x,y) for x,y in image.items() if x<y))
    return result


def run():
    totals = Counter()
    for d,k,b in ((0,1,1),(1,1,1),(1,2,1),(2,1,2),(1,2,2),(1,3,1),(0,1,4)):
        rows,names = signed_fixture(d,k,b,1204+16*d+4*k+b)
        codegrees = Counter(tuple(sorted(pair)) for row in rows for pair in combinations(map(abs,row),2))
        assert set(codegrees.values())=={b*(1<<k)}
        try:
            list(fiber_charts(rows))
        except ValueError as exc:
            assert "same pair" in str(exc)
        else:
            raise AssertionError("the printed instance must have repeated pairs")
        model = AnonymousQuartets(rows)
        assert set(map(len,model.sites.values()))=={b}
        expected = expected_partitions(names,d,k,b)
        charts = {canonical(pairs) for pairs,_ in model.charts()}
        assert charts==expected
        assert len(charts)==1+((1<<d)-1)*(1<<k)
        word,stats,received = model.passing_word()
        ordinary,parity = literal_counts(rows,word)
        assert stats["loss"]==ordinary and stats["parity_errors"]==parity and 12*ordinary<=len(rows)
        for dec in (False,True):
            count,native = native_scores(received,word,dec)
            assert native==ordinary
            totals["native"] += count
        if b>1:
            classes = next(iter(charts))
            physical = [tuple(pair) for u,v in classes
                        for pair in zip(model.sites[u],model.sites[v][::-1],strict=True)]
            assert valid_partition([tuple(map(abs,row)) for row in rows],physical)
            assert factorial(b)**len(classes)>1
        totals.update(sources=1,quotient_charts=len(charts),raw=len(rows),raw_losses=ordinary)
    print("Signed anonymous lifts with repeated pairs",dict(totals))


if __name__=="__main__":
    run()
