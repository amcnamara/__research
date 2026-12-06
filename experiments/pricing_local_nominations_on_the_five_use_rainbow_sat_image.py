"""A fully specified low-loss word on either promise of the forward rainbow SAT print."""

from collections import Counter
from itertools import product
from random import Random

from exactly_five_uses_for_sat_with_a_signed_rainbow_witness import five_block


def local_nominations(source):
    # With three occurrences, scale the conditional mixed-variable probability
    # by 27. Only the three variables in the current clause change their price.
    present, used = Counter(), Counter()
    def cost(yes, done):
        missing = 3-done
        unanimous_yes = 3**done if yes == done else 0
        unanimous_no = 3**done * 2**missing if yes == 0 else 0
        return 27 - unanimous_yes - unanimous_no
    chosen = []
    for row in source:
        scores = [sum(cost(present[v]+(i==k), used[v]+1) for i,v in enumerate(row)) for k in range(3)]
        k = min(range(3), key=scores.__getitem__)
        chosen.append(k)
        for i,v in enumerate(row):
            present[v] += i == k
            used[v] += 1
    mixed = sum(0 < present[v] < 3 for v in used)
    assert all(degree==3 for degree in used.values()) and 3*mixed <= 2*len(source)
    return tuple(chosen), mixed


def nominated_arcs(image, chosen):
    edges, _ = five_block()
    arcs, roles = {}, {}
    for k, names in zip(chosen, image.names, strict=True):
        for index, (site, (u,v)) in enumerate(zip(names, edges, strict=True)):
            candidate = u[k], v[k]
            if 108 <= index < 138:
                role = int((index-108)//10 == k)
                if site not in roles or role < roles[site]:
                    arcs[site], roles[site] = candidate, role
            else:
                arcs[site] = candidate
    return arcs


def received_signed_majority(clauses):
    counts = Counter(lit for row in clauses for lit in row)
    sites = {abs(lit) for lit in counts}
    if any(counts[v]+counts[-v] != 5 for v in sites):
        raise ValueError("expected exactly five literal occurrences per site")
    return {v: int(counts[v] > counts[-v]) for v in sites}


def price_controls():
    from check_exactly_five_uses_on_the_signed_rainbow_sat_promise import POSITIVE, NEGATIVE
    from check_the_occurrences_and_words_of_the_signed_rainbow_reduction import boolean_score, complete_native
    from compiling_cubic_exact_one_to_signed_rainbow_sat import regularize_five
    from exactly_five_uses_for_sat_with_a_signed_rainbow_witness import compile_five
    from six_occurrences_for_the_signed_rainbow_sat_promise import PORT
    comparisons = []
    for before, after, shift in product(range(2), range(2), range(3)):
        order = lambda x: (x + shift) % 3
        bits = [order(u[before]) < order(v[before]) for u,v in PORT]
        pairs = [(u[after],v[after]) for u,v in PORT]
        price = sum((order(a)==0 and not bit) or (order(b)==0 and bit)
                    for (a,b),bit in zip(pairs,bits,strict=True))
        comparisons.append((before,after,shift,price))
        if (before,after) == (0,1):
            diffs = [i for i,((a,b),bit) in enumerate(zip(pairs,bits),1)
                     if bit != (order(a) < order(b))]
            unforced = [i for i in diffs if all(order(x)!=0 for x in pairs[i-1])]
            assert len(diffs)==3 and unforced==[(4,5,3)[shift]]
        assert before != after or price == 0
        assert (before,after) != (0,1) or price == 2
    for old in (POSITIVE, NEGATIVE):
        image = compile_five(old)
        raw = tuple(image.clauses())
        reg, copies = regularize_five(raw)
        optimum = min(sum(sum(bits[v] for v in row)!=1 for row in old) for bits in product((0,1),repeat=6))
        histogram = Counter()
        for ballot in product(range(3), repeat=6):
            counts = Counter(row[k] for row,k in zip(old,ballot,strict=True))
            mixed = sum(counts[v] in (1,2) for v in range(6))
            histogram[mixed] += 1
        assert optimum <= min(histogram) <= 2*optimum
        assert sum(m*c for m,c in histogram.items()) == 4*3**6
        chosen, mixed = local_nominations(old)
        arcs = nominated_arcs(image, chosen)
        costs = []
        for s in range(3):
            word = {v:int((a+s)%3 < (b+s)%3) for v,(a,b) in arcs.items()}
            costs.append(boolean_score(raw, word))
        assert costs == [4*mixed]*3
        word = {name:int((arcs[v][0]+s)%3 < (arcs[v][1]+s)%3) for (v,s,_),name in copies.items()}
        assert boolean_score(reg,word) == 60*mixed
        native = [complete_native(reg, word, d) for d in (False,True)]
        assert all(r[2] == 60*mixed for r in native)
        rng = Random(52510428)
        sites = list(range(1, len(word)+1))
        names = [0] + [a*rng.choice((-1,1)) for a in rng.sample(sites, len(sites))]
        received = [tuple(names[abs(a)]*(1 if a>0 else -1) for a in rng.sample(row,3)) for row in reg]
        rng.shuffle(received)
        majority = received_signed_majority(received)
        assert boolean_score(received, majority) == 540*len(old)
        signed = Counter(x for row in raw for x in row)
        predicted = {v:int(signed[-v]<=2) for v in {abs(x) for x in signed}}
        assert all(boolean_score(raw[i:i+564],predicted)==27 for i in range(0,len(raw),564))
        assert sum(5-signed[v]-signed[-v] for v in predicted if not predicted[v])==27*len(old)
        majority_native = [complete_native(received, majority, d) for d in (False,True)]
        assert all(r[2] == 540*len(old) for r in majority_native)
        print("scrambled received signed majority",majority_native,flush=True)
        print("source loss",optimum,"all ballots",sorted(histogram.items()),"chosen",chosen,
              "mixed",mixed,"rotated costs",costs,"native",native,flush=True)


if __name__ == "__main__":
    price_controls()
