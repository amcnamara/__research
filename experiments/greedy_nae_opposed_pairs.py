"""Exact opposed-pair decision trees on an articulation chain of signed NAE triples."""

from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from itertools import combinations, permutations
from math import comb, isqrt


def instance(k, gauge):
    blocks = []
    for i in range(k):
        sites = (2*i, 2*i+1, 2*i+2)
        rows = []
        for singleton in range(3):
            signs = tuple(((gauge>>site)&1) ^ (j==singleton) for j,site in enumerate(sites))
            rows.append(tuple(-(site+1) if s else site+1 for site,s in zip(sites,signs)))
        blocks.append(rows)
    return blocks


def tables(k, gauge):
    rows = [row for block in instance(k,gauge) for row in block]
    word_count = 1 << (2*k+1)
    all_words = (1<<word_count)-1
    opposed, valid, losses = [], [], [0]*word_count
    for row in rows:
        pairs = [0,0,0]
        ok = 0
        for word in range(word_count):
            literals = [((word>>(abs(a)-1))&1) ^ (a<0) for a in row]
            # Two ordinary clauses are the original literal triple and its complement.
            ordinary_loss = int(not any(literals)) + int(all(literals))
            losses[word] += ordinary_loss
            if ordinary_loss==0:
                ok |= 1<<word
            for l,(i,j) in enumerate(combinations(range(3),2)):
                if literals[i]!=literals[j]:
                    pairs[l] |= 1<<word
        assert ok==pairs[0]|pairs[1]|pairs[2]
        opposed.append(pairs)
        valid.append(ok)
    assert Counter(losses)=={j: 2*comb(k,j)*3**j for j in range(k+1)}
    return all_words,opposed,valid,losses


def round_order(k):
    return tuple(3*i+j for j in range(3) for i in range(k))


def survival(all_words, opposed, valid, order, lookahead=0):
    future = []
    for t in range(len(order)):
        eligible = all_words
        for j in order[t+1:t+1+lookahead]:
            eligible &= valid[j]
        future.append(eligible)

    @cache
    def value(t, domain):
        if t==len(order):
            assert domain.bit_count()==2
            return Fraction(1)
        choices = [domain&pair for pair in opposed[order[t]] if domain&pair&future[t]]
        if not choices:
            return Fraction(0)
        return sum(value(t+1,child) for child in choices)/len(choices)

    return value(0,all_words)


def best_schedule(all_words, opposed):
    @cache
    def value(remaining, domain):
        if not remaining:
            assert domain.bit_count()==2
            return Fraction(1)
        best = Fraction(0)
        for j,pairs in enumerate(opposed):
            if remaining & (1<<j):
                children = [domain&p for p in pairs if domain&p]
                if children:
                    candidate = sum(value(remaining^(1<<j),d) for d in children)/len(children)
                    best = max(best,candidate)
        return best
    return value((1<<len(opposed))-1,all_words)


def compulsory_prefix(all_words, opposed, losses, prefix, k):
    law = {all_words: Fraction(1)}
    for j in prefix:
        after = defaultdict(Fraction)
        for domain,mass in law.items():
            children = [domain&p for p in opposed[j] if domain&p]
            assert children
            for child in children:
                after[child] += mass/len(children)
        law = after
    loss_layers = [sum(1<<w for w,v in enumerate(losses) if v==j) for j in range(k+1)]
    result = Counter()
    for domain,mass in law.items():
        forced = next(j for j,layer in enumerate(loss_layers) if domain&layer)
        result[forced] += mass
    assert result=={j: Fraction(comb(k,j)*4**j*5**(k-j),9**k) for j in range(k+1)}
    return len(law)


def recover(blocks):
    word = 0
    for i, rows in enumerate(blocks):
        forbidden = set()
        for row in rows:
            code = sum((lit<0)<<j for j,lit in enumerate(row))
            forbidden.add(code^(7 if code&1 else 0))
        missing, = {0,2,4,6}-forbidden
        left = (word>>(2*i))&1
        local = missing^(7 if left else 0)
        word |= local<<(2*i)
    return word


def check_rounds():
    schedules = switches = windows = prefixes = 0
    for k in range(1,5):
        n=2*k+1
        order=round_order(k)
        for gauge in range(1 << n):
            recovered = recover(instance(k,gauge))
            assert recovered in (gauge, gauge^((1<<n)-1))
            switches += 1
        gauges = range(1<<n) if k<=2 else (0, (1<<n)//3, (1<<n)-5)
        for gauge in gauges:
            all_words,opposed,valid,losses = tables(k,gauge)
            assert survival(all_words,opposed,valid,order)==Fraction(5,9)**k
            prefixes += compulsory_prefix(all_words,opposed,losses,order[:2*k],k)
            for w in range(3*k+1):
                expected = Fraction(5,9)**k if w<k else Fraction(2,3)**k if w<2*k else 1
                assert survival(all_words,opposed,valid,order,w)==expected
                windows += 1
            if k<=2 and gauge==0:
                for sequence in permutations(order):
                    assert survival(all_words,opposed,valid,sequence)==Fraction(5,9)**k
                    schedules += 1
                assert best_schedule(all_words,opposed)==Fraction(2,3)**k
    return schedules,switches,windows,prefixes


def passing(k, gap):
    fair = sum(Fraction(comb(k,j)*3**j,4**k) for j in range(k+1) if j<3*gap*k)
    complete = Fraction(5,9)**k
    return complete+(1-complete)*fair


def linear_block():
    # Each triple is (head, other, other). Only the head literal is negated.
    rows = [(0,1,2),(0,3,6),(0,4,8),(0,5,7),(1,3,8),(4,1,7),
            (6,1,5),(3,2,7),(2,4,6),(8,2,5),(5,3,4),(7,6,8)]
    pairs = [tuple(sorted(p)) for row in rows for p in combinations(row,2)]
    assert len(set(pairs))==len(pairs)==36
    assert set(Counter(i for row in rows for i in row).values())=={4}
    histogram = Counter()
    for word in range(512):
        bit = lambda i: (word>>i)&1
        loss = sum(bit(j)==bit(l)!=bit(i) for i,j,l in rows)
        histogram[loss] += 1
        assert (loss==0)==(word in (0,511))
    assert tuple(histogram[j] for j in range(13))==(2,48,168,152,82,24,16,16,0,0,4,0,0)
    moment = sum(Fraction(count,512*(1<<j)) for j,count in histogram.items())
    assert moment==Fraction(23873,131072) and 8*moment**2<Fraction(4,9)
    # With zero at vertex 0, a possible set of ones has size at most four.
    # It would contain a directed cycle of its heads' required equal neighbors.
    forbidden = [set((j,l)) for i,j,l in rows if i==0]
    graph = {i:(j,l) for i,j,l in rows if i}
    short = []
    for length in (2,3,4):
        for cycle in permutations(graph,length):
            if cycle[0]!=min(cycle):
                continue
            if all(cycle[(s+1)%length] in graph[v] for s,v in enumerate(cycle)):
                assert any(pair.issubset(cycle) for pair in forbidden)
                short.append(length)
    assert short == [4]*12
    return len(short)


if __name__=="__main__":
    schedules,switches,windows,prefixes = check_rounds()
    print(f"Verified {schedules} complete clause orders, {switches} signed witness decodings, "
          f"{windows} exact lookahead laws, and {prefixes:,} reachable prefix domains.")
    print("Exhaustive adaptive scheduling on one and two blocks attains (2/3)^k.")
    print(f"Verified all 512 words on the linear nine-site block and its {linear_block()} short directed cycles.")
    for k in (32,64,128):
        selectors = (isqrt(8*k)+1)**2
        assert selectors<=10*k and 16*(2*k+1)-570*k+selectors<=16*(1-33*k)
        print(f"{k} blocks, gap 1/8: fixed-order finish {float(Fraction(5,9)**k):.8g}, "
              f"passing after fair fallback {float(passing(k,Fraction(1,8))):.8g}.")
