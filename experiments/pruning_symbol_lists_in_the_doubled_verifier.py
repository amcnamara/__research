"""Exact rank, deletion, and fixed-list controls on doubled ten-symbol SAT."""

from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, product
from random import Random

from ten_symbol_affine_section_cost import SYMBOLS


ROWS = [sum(v << j for j, v in enumerate(bits)) for bits in SYMBOLS]
PLANES = [tuple(v for v in range(1, 8) if (v & normal).bit_count() % 2 == 0)
          for normal in range(1, 8)]


def symbol_list(values):
    return tuple(ROWS.index(x) for x in values)


@cache
def table(labels):
    result = {}
    for bits in range(1 << len(labels)):
        size = bits.bit_count()
        if size % 2 == 0:
            continue
        word = 0
        for i, symbol in enumerate(labels):
            if bits >> i & 1:
                word ^= ROWS[symbol]
        result[word] = min(size, result.get(word, 11))
    return result


def ports(x, clause):
    scope, neg = clause
    return neg ^ sum(((x >> i) & 1) << j for j, i in enumerate(scope))


def infeasible_matching(remaining, false_scopes):
    # Enumerate Hall witnesses directly. Distinct base clauses each have two slots.
    sites = [i for i in range(remaining.bit_length()) if remaining >> i & 1]
    return any(len(sub) > 2*sum(bool(set(sub) & set(c)) for c in false_scopes)
               for size in range(1,len(sites)+1) for sub in combinations(sites,size))


def exact_pruning(n, clauses, x):
    all_words = (1 << (1 << n))-1
    surviving, anchors = all_words, 0
    tests, missed = [], []
    for c in clauses:
        original = ports(x,c)
        local = [ports(y,c) for y in range(1 << n)]
        if original:
            surviving &= sum((v == original) << y for y,v in enumerate(local))
            anchors |= sum(1 << i for i in c[0])
        else:
            missed.append(c)
            choices = set()
            for a,b in product(PLANES, repeat=2):
                possible = table(symbol_list(a)).keys() & table(symbol_list(b)).keys()
                choices.add(sum((v in possible) << y for y,v in enumerate(local)))
            tests.append(choices)
    unique = False
    union = 0
    for config in product(*tests):
        mask = surviving
        for part in config:
            mask &= part
        unique |= mask == 1 << x
        union |= mask
    free = ((1 << n)-1) ^ anchors
    assert unique != infeasible_matching(free,[c[0] for c in missed])
    expected = [y for y in range(1 << n) if (y ^ x) & anchors == 0]
    assert union == sum(1 << y for y in expected)
    assert sum(not ports(x ^ free,c) for c in clauses) == min(
        sum(not ports(y,c) for c in clauses) for y in expected)
    return unique


def make_lists(x,y,clause):
    pair = {ports(x,clause), ports(y,clause)}
    if 0 not in pair:
        a = symbol_list(sorted(pair))
        return a,a
    p = next(iter(pair - {0}), 1)
    line1, line2, *_ = [a for a in PLANES if p in a]
    return symbol_list(line1), symbol_list(line2)


def objective(x, instance):
    violation = support = 0
    for c,a,b in instance:
        p = ports(x,c)
        if p not in table(a) or p not in table(b):
            return None
        violation += 2*(p == 0)
        support += table(a)[p] + table(b)[p]
    return violation, support


def orientations(n, instance):
    graph = defaultdict(list)
    for (scope,neg),a,b in instance:
        allowed = sorted(table(a).keys() & table(b).keys())
        if not allowed:
            return None
        assert len(allowed) <= 2
        baseline = allowed[0] ^ neg
        changes = allowed[0] ^ allowed[-1]
        group = [j for j in range(3) if changes >> j & 1]
        for j,i in enumerate(scope):
            if changes >> j & 1:
                v = scope[group[0]]
                sign = ((baseline >> j) ^ (baseline >> group[0])) & 1
            else:
                v,sign = n, (baseline >> j) & 1
            graph[i].append((v,sign))
            graph[v].append((i,sign))
    known, parts = {}, []
    for start in [n,*range(n)]:
        if start in known:
            continue
        known[start] = 0
        queue = [start]
        comp = 0
        while queue:
            i = queue.pop()
            comp |= 1 << i
            for j,sign in graph[i]:
                val = known[i] ^ sign
                if j in known:
                    if known[j] != val:
                        return None
                else:
                    known[j] = val
                    queue.append(j)
        if start != n:
            parts.append(comp)
    word = sum(v << i for i,v in known.items())
    return word, parts


def decode(n, instance):
    desc = orientations(n,instance)
    if desc is None:
        return None
    x, choices = desc
    results = []
    for index in (0,1):
        y = x
        for direction in choices:
            if objective(y ^ direction,instance)[index] < objective(y,instance)[index]:
                y ^= direction
        results.append(objective(y,instance)[index])
    return tuple(results), len(choices)


def odd_loss(rows):
    weights = [sum(row) for row in rows]
    return sum(w != 1 for w in weights) if all(w % 2 for w in weights) else 99


def complement_cost(x,q):
    return min(odd_loss([(x,q,f),(a,b,f),(a,b,g),(f,g,c)])
               for f,g,a,b,c in product(range(2),repeat=5))


def cutover():
    restricted = symbol_list((3,5,6))
    assert table(restricted) == {0:3,3:1,5:1,6:1}
    checked = 0
    for neg, x in product(range(8),repeat=2):
        best = 999
        for q,s in product(range(8),repeat=2):
            counts = [((x >> j)&1,(q >> j)&1,(s >> j)&1,(neg >> j)&1) for j in range(3)]
            if any(t and a != b for a,b,_,t in counts):
                continue
            wiring = sum(complement_cost(a,b) for a,b,_,t in counts if not t)
            for slack in range(8):
                rows = [tuple((s >> j)&1 for j in range(3))]
                rows.extend((c,b,(slack >> j)&1) for j,(_,b,c,_) in enumerate(counts))
                cost = wiring + odd_loss(rows)
                best = min(best,cost)
                # Physical complement translates an odd tuple to its unique
                # section; the per-copy excess is twice its exact-one failure.
                for row in rows:
                    if sum(row)%2:
                        physical = sum((1-a) << j for j,a in enumerate(row))
                        assert table(restricted)[physical]-1 == 2*(sum(row) != 1)
        assert best == int((x ^ neg) == 0)
        checked += 1
    return checked


def main():
    rng = Random(99173)
    scenarios = [(3,[((0,1,2),0)]), (5,[((0,1,2),0),((2,3,4),0)]),
                 (4,[((0,1,2),0),((1,2,3),0)]),
                 (4,[((0,1,2),0),((0,1,2),0),((1,2,3),0)])]
    for _ in range(15):
        n = rng.choice((4,5))
        c = [(tuple(rng.sample(range(n),3)),rng.randrange(8)) for _ in range(3)]
        if len(set(i for s,_ in c for i in s)) == n:
            scenarios.append((n,c))
    outcomes = Counter(exact_pruning(n,c,x) for n,c in scenarios for x in range(1 << n))
    assert set(outcomes) == {False,True}
    cases = 0
    for _ in range(100):
        n = 5
        x,y = rng.randrange(32),rng.randrange(32)
        clauses = [(tuple(rng.sample(range(n),3)),rng.randrange(8)) for _ in range(7)]
        instance = [(c,*make_lists(x,y,c)) for c in clauses]
        assert all(objective(w,instance) is not None for w in (x,y))
        if cases%2:
            # Arbitrary additional deletions can create contradictions. They
            # need not preserve the fixed-word minimum even on a surviving tuple.
            instance = [(c,tuple(i for i in a if rng.randrange(5)),
                         tuple(i for i in b if rng.randrange(5))) for c,a,b in instance]
        observed = decode(n,instance)
        feasible = [v for w in range(1 << n) if (v:=objective(w,instance)) is not None]
        assert (observed is None) == (not feasible)
        if feasible:
            score, dim = observed
            assert len(feasible) == 1 << dim
            assert score == tuple(map(min,zip(*feasible)))
        cases += 1
    m = 12
    cycle = []
    for i in range(m):
        scope = (i,m+i,m+(i+1)%m)
        cycle.extend([(scope,i%2),(scope,7 ^ (i%2))])
    x,y = 0,(1 << m)-1
    instance = [(c,*make_lists(x,y,c)) for c in cycle]
    assert objective(x,instance)[0] == objective(y,instance)[0] == m
    assert decode(2*m,instance) == ((0,4*m),m)
    print(f'{sum(outcomes.values())} fixed words checked against all distinct paired '
          f'Fano-plane meets, including {outcomes[False]} Hall failures. {cases} '
          f'fixed-list optima compared with all 32 global words.')
    print(f'Connected 24-site cycle: both seeds fail 12/48 doubled clauses, '
          f'optimal recombination fails zero. {cutover()} signed input/word '
          f'patterns verified the odd-constrained gap transfer.')


if __name__ == '__main__':
    main()
