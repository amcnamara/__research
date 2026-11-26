"""Checks of semantic Horn phase, closure agreement, and the mixed-case boundary."""

from itertools import combinations, product
from random import Random


def hold(clause, word):
    return any(bool(word >> (abs(lit)-1) & 1) == (lit > 0) for lit in clause)


def models(clauses, n):
    return {x for x in range(1<<n) if all(hold(c,x) for c in clauses)}


def project_group(private, public, n, b):
    full = (1<<len(private))-1
    supply = [sum(hold(c,x)<<i for i,c in enumerate(private)) for x in range(1<<n)]
    dead = [sum(hold(c,y)<<i for i,c in enumerate(public)) for y in range(1<<b)]
    relation = {y for y,dy in enumerate(dead) if any((dy|s)==full for s in supply)}
    failing = {z for z in range(1<<len(private)) if all((z|s)!=full for s in supply)}
    cnf = []
    for z in failing:
        if any(z != t and (z&t)==z for t in failing):
            continue
        clause = {lit for i,c in enumerate(public) if not (z>>i&1) for lit in c}
        if all(-lit not in clause for lit in clause):
            cnf.append(sorted(clause))
    assert models(cnf,b) == relation
    prime = []
    for clause in cnf:
        c = list(clause)
        for lit in clause:
            candidate = [x for x in c if x!=lit]
            if all(hold(candidate,w) for w in relation):
                c = candidate
        assert all(any(not hold([z for z in c if z!=lit],w) for w in relation) for lit in c)
        prime.append(c)
    assert models(prime,b) == relation
    return relation,prime


def rename(clauses, mask):
    return [[-lit if mask>>(abs(lit)-1)&1 else lit for lit in c] for c in clauses]


def horn_phases(clauses, n):
    return {m for m in range(1<<n)
            if all(sum(x>0 for x in c)<=1 for c in rename(clauses,m))}


def phase_exists(clauses):
    # Reachability in the independent pairwise-implication graph.
    graph = {}
    for c in clauses:
        for x,y in combinations(c,2):
            graph.setdefault(x,set()).add(-y)
            graph.setdefault(y,set()).add(-x)
    def reaches(x):
        stack = [x]
        found = {x}
        while stack:
            for y in graph.get(stack.pop(), ()):
                if y not in found:
                    found.add(y)
                    stack.append(y)
        return found
    return not any(-x in reaches(x) and x in reaches(-x) for x in graph if x>0)


def forward(clauses, start):
    x = start
    while True:
        old = x
        for c in clauses:
            if any(lit<0 and not x>>(-lit-1)&1 for lit in c):
                continue
            positive = [lit for lit in c if lit>0]
            assert len(positive) <= 1
            if not positive:
                return None
            x |= 1<<(positive[0]-1)
        if x == old:
            return x


def semantic_checks(rng):
    groups = positive = queries = 0
    for _ in range(200):
        b = rng.randint(2,5)
        allwords = set(range(1<<b))
        clauses = []
        relations = []
        for _ in range(rng.randint(2,4)):
            n = rng.randint(1,3)
            private,public = [],[]
            for _ in range(rng.randint(2,6)):
                p = rng.sample(range(1,n+1),rng.randint(0,min(2,n)))
                q = rng.sample(range(1,b+1),rng.randint(0,min(b,3-len(p))))
                private.append([lit if rng.randrange(2) else -lit for lit in p])
                public.append([lit if rng.randrange(2) else -lit for lit in q])
            rel,prime = project_group(private,public,n,b)
            relations.append(rel)
            clauses += prime
            groups += 1
        phases = horn_phases(clauses,b)
        direct = {p for p in allwords if all((((x^p)&(y^p))^p) in rel
                  for rel in relations for x in rel for y in rel)}
        assert phases == direct and phase_exists(clauses) == bool(phases)
        if not phases:
            continue
        positive += 1
        p = min(phases)
        horn = rename(clauses,p)
        common = {x^p for x in set.intersection(*relations)}
        sign = rng.randrange(1<<b)
        for ones in allwords:
            if ones & ~sign:
                continue
            zeros = sign ^ ones
            result = forward(horn,ones)
            candidates = {x for x in common if (x&sign)==ones}
            assert bool(candidates) == (result is not None and not result&zeros)
            if candidates:
                assert result in candidates and all((result&x)==result for x in candidates)
            queries += 1
    return groups,positive,queries


def prime_gain():
    rows = [[1,s*2,t*3] for s,t in product((-1,1),repeat=2)]
    assert not phase_exists(rows)
    relation, prime = project_group([[] for _ in rows],rows,0,3)
    assert relation == {1,3,5,7} and all(c==[1] for c in prime)
    assert phase_exists(prime)
    return len(prime)


def copy_check(rng):
    total = admitted = 0
    for _ in range(200):
        n = rng.randrange(3,6)
        formula = [[x if rng.randrange(2) else -x
                    for x in rng.sample(range(1,n+1),3)]
                   for _ in range(rng.randint(4,10))]
        if rng.randrange(2):
            formula += [[-lit for lit in c] for c in formula]
        groups = [[] for _ in range(n)]
        expanded = []
        count = 0
        for clause in formula*3:
            row = []
            for lit in clause:
                count += 1
                groups[abs(lit)-1].append(count)
                row.append(count if lit>0 else -count)
            expanded.append(row)
        for g in groups:
            expanded += [[-u,v] for u,v in zip(g,g[1:]+g[:1])]
        good = phase_exists(formula)
        assert good == bool(horn_phases(formula,n)) == phase_exists(expanded)
        split, per_variable = [],[[] for _ in range(count)]
        idx = 0
        for clause in expanded:
            public = []
            for lit in clause:
                idx += 1
                per_variable[abs(lit)-1].append((idx,lit>0))
                public.append(idx)
            split.append(public)
        for g in per_variable:
            split += [[-u,-v] for (u,s),(v,t) in combinations(g,2) if s!=t]
        assert phase_exists(split) == good
        total += 1
        admitted += good
    return total,admitted


def k4(letters, start):
    a,b,c,d = range(start,start+4)
    return [[-a,b],[-c,d]] + [[s,t,g] for (s,t),g in zip(product((a,-b),(c,-d)),letters)]


def wrapped():
    # Four boundary variables first, p fifth, then each four-vertex private gadget.
    clauses = k4([5,5,-1,-2],6) + k4([-5,-5,3,3],10) + k4([-5,-5,4,4],14)
    assert not phase_exists(clauses)
    feasible = {x&15 for x in models(clauses,17)}
    assert feasible == {x for x in range(16) if (x&3)!=3 or (x&12)==12}
    return len(feasible)


def obstruction():
    comparisons = 0
    for n in range(1,7):
        z = 2*n+1
        gate = z
        level = []
        rules = []
        for i in range(n):
            gate += 1
            rules.extend([[-(2*i+1),gate],[-(2*i+2),gate]])
            level.append(gate)
        while len(level)>1:
            a,b = level.pop(),level.pop()
            gate += 1
            rules.append([-a,-b,gate])
            level.append(gate)
        rules.append([-level[0],z])
        # Add a second, distinct consequence per implication as in each mixed block.
        dummy = [[*c[:-1],gate+i+1] for i,c in enumerate(rules)]
        for boundary in range(1<<(2*n+1)):
            c = forward(rules+dummy,boundary)
            actual = (c & ((1<<z)-1)) == boundary
            expect = bool(boundary>>(z-1)&1) or any(((boundary>>(2*i))&3)==0 for i in range(n))
            assert actual == expect
            comparisons += 1
        bad = [sum(1<<(2*i+b) for i,b in enumerate(choice)) for choice in product(range(2),repeat=n)]
        assert all(any((((u&v)>>(2*i))&3)==0 for i in range(n)) for u,v in combinations(bad,2))
    return comparisons


if __name__ == '__main__':
    print('private projections, common phases accepted, visible closures checked:',
          *semantic_checks(Random(997614)))
    print('individually minimized clauses in the strict semantic example:', prime_gain())
    print('occurrence-copy sources tested and admitted:', *copy_check(Random(9021)))
    print('satisfiable boundary assignments of the nonrenamable wrapped group:', wrapped())
    print('explicit mixed-family boundary evaluations:', obstruction())
