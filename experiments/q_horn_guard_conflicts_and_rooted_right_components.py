"""Exact controls for implicit q-Horn decoding and rooted raw guard conflicts."""

from collections import Counter
from functools import lru_cache
import re
import subprocess
from fractions import Fraction
from itertools import combinations, product
from random import Random

from learning_guard_clauses_from_raw_implications import binary, bit, raw_loss, separation, truth
from three_hole_augmentations import two_sat


def cycle_compile(clauses):
    blocks = []
    next_site = 1
    for clause in clauses:
        positions = clause if len(clause) == 3 else clause+clause
        assert len(positions) in (3,4)
        k = len(positions)
        for j, lit in enumerate(positions):
            x, y = next_site+j, next_site+(j+1) % k
            blocks.append((abs(lit), int(lit < 0), x, -y if j == k-1 else y))
        next_site += k
    return blocks


def weight(lit, weights):
    p = weights[abs(lit) - 1]
    return p if lit > 0 else 2-p


def find_weights(clauses, n, integral=False):
    # Independent finite feasibility oracle. Weights are doubled for exactness.
    # The theorem uses an LP for unbounded input sizes.
    domain = (0, 2) if integral else (1, 0, 2)
    return next((w for w in product(domain, repeat=n)
                 if all(sum(weight(l,w) for l in c) <= 2 for c in clauses)), None)


def solve(blocks, n):
    learned = []
    all_small = set()
    w = (2,)*n
    calls = restarts = 0
    while True:
        heads, binaries = set(), set()
        while True:
            model = two_sat(n, binaries)
            if model is None:
                return 'refute', calls, restarts
            guards = 0
            for i, wi in enumerate(w, start=1):
                if wi == 1:
                    value = i in model
                else:
                    value = (i in heads) if wi == 2 else (-i not in heads)
                guards |= int(value) << (i-1)
            calls += 1
            c, right_clauses = separation(blocks, guards)
            if c is None:
                nr = max(abs(x) for b in blocks for x in b[2:])
                true_right = two_sat(nr, right_clauses)
                assert true_right is not None
                rights = sum(1 << (i-1) for i in true_right)
                assert raw_loss(blocks, guards, rights) == 0
                return 'word', calls, restarts
            learned.append(c)
            small = set(combinations(c, 2)) | set(combinations(c, 3))
            if sum(weight(l,w) for l in c) > 2:
                assert any(sum(weight(l,w) for l in s) > 2 for s in small-all_small)
                all_small.update(small)
                w = find_weights(learned, n)
                if w is None:
                    return 'obstruction', calls, restarts
                restarts += 1
                break
            all_small.update(small)
            pos = [l for l in c if weight(l,w) == 2]
            if pos:
                assert len(pos) == 1 and pos[0] not in heads
                heads.add(pos[0])
            else:
                short = tuple(l for l in c if weight(l,w) == 1)
                if not short:
                    return 'refute', calls, restarts
                pair = short if len(short) == 2 else (short[0], short[0])
                assert pair not in binaries
                binaries.add(pair)


def class_controls():
    strict = [(-1,s*2,t*3) for s,t in product((-1,1), repeat=2)]
    assert find_weights(strict,3) and find_weights(strict,3,integral=True) is None
    clauses = list(product((-1,1), (-2,2), (-3,3)))
    reject_seven = clauses[:-1]
    assert find_weights(reject_seven,3) is None
    masses = Counter(l for c in reject_seven for l in c)
    assert sum(min(masses[i], masses[-i]) for i in (1,2,3)) == 9
    # Four parity patterns avoiding the omitted row attain the small-support bound.
    subset, = [s for s in combinations(reject_seven, 4)
               if all(sum(i in c for c in s) == 2 for i in (1,2,3))
               and all(sum(l > 0 for l in c) % 2 == 0 for c in s)]
    dual = sum(min(Fraction(sum(i in c for c in subset),4),
                   Fraction(sum(-i in c for c in subset),4)) for i in (1,2,3))
    assert dual == Fraction(3,2)

    rng = Random(84431)
    outcomes = Counter()
    actual_calls = resets = qhorn = 0
    families = [(3,strict),(3,reject_seven),(3,clauses),
                (2,list(product((-1,1),(-2,2))))]
    for _ in range(180):
        n = rng.randint(3,5)
        all_clauses = [tuple(sign*i for sign,i in zip(signs, scope))
                       for scope in combinations(range(1,n+1),3)
                       for signs in product((-1,1),repeat=3)]
        families.append((n,rng.sample(all_clauses,rng.randint(1,min(15,len(all_clauses))))))
    for n, source in families:
        sat = any(all(any(truth(l,y) for l in c) for c in source) for y in range(1 << n))
        structured = find_weights(source,n) is not None
        result, calls, reset = solve(cycle_compile(source),n)
        assert (result != 'refute' or not sat) and (result != 'word' or sat)
        assert not structured or result == ('word' if sat else 'refute')
        assert calls <= (1+4*n**2+8*n**3)*(2+n+2*n+4*n**2)
        outcomes[result] += 1
        actual_calls += calls
        resets += reset
        qhorn += structured
    assert all(outcomes[k] for k in ('word','refute','obstruction')) and resets
    return outcomes, actual_calls, resets, qhorn, dual


def z3_query(lines, names):
    program = '\n'.join(lines+['(check-sat)', '(get-value ('+' '.join(names)+'))'])
    process = subprocess.run(['z3','-in'], input=program, text=True, capture_output=True)
    parts = process.stdout.splitlines()
    if parts[0] == 'unsat':
        return None
    assert parts[0] == 'sat', (process.stdout,process.stderr)
    tokens = iter(re.findall(r'\(|\)|[^()\s]+', ' '.join(parts[1:])))
    def nested(token):
        if token != '(':
            return token
        out = []
        for t in tokens:
            if t == ')':
                return out
            out.append(nested(t))
        raise ValueError('Missing parenthesis')
    def rational(tree):
        if isinstance(tree,str):
            return Fraction(tree)
        op, a, b = tree
        assert op == '/'
        return rational(a)/rational(b)
    return {name:rational(value) for name,value in nested(next(tokens))}


def smt_sum(items):
    terms = list(items)
    return '(+ '+' '.join(terms)+')' if terms else '0'


@lru_cache(maxsize=512)
def strict_model(n, subsets):
    names = [f'x{i}' for i in range(1,n+1)]
    lines = []
    for x in names:
        lines.extend([f'(declare-const {x} Real)',f'(assert (and (<= 0 {x}) (<= {x} 1)))'])
    for subset in subsets:
        total = smt_sum(f'x{lit}' if lit > 0 else f'(- 1 x{-lit})' for lit in subset)
        lines.append(f'(assert (< (* 5 {total}) 6))')
    model = z3_query(lines,names)
    return None if model is None else tuple(model[x] for x in names)


def small_sets(family):
    return tuple(sorted({s for c in family for k in (2,3) for s in combinations(c,k)}))


def dual_certificate(n, family):
    small = list(family)
    for c in list(small):
        reduced = [d for d in small if d != c]
        if strict_model(n,small_sets(reduced)) is None:
            small = reduced
    assert len(small) <= n+1
    names = [f'z{j}' for j in range(len(small))]
    lines = [line for z in names for line in (f'(declare-const {z} Real)',f'(assert (>= {z} 0))')]
    lines.append(f'(assert (= {smt_sum(names)} 1))')
    for i in range(1,n+1):
        lines.append(f'(declare-const m{i} Real)')
        for lit in (i,-i):
            mass = smt_sum(z for z,c in zip(names,small) if lit in c)
            lines.append(f'(assert (<= m{i} {mass}))')
    total = smt_sum(f'm{i}' for i in range(1,n+1))
    lines.append(f'(assert (>= (* 5 {total}) 6))')
    law = z3_query(lines,names)
    assert law is not None and sum(law.values()) == 1 and min(law.values()) >= 0
    def mass(lit):
        return sum(law[z] for z,c in zip(names,small) if lit in c)
    score = sum(min(mass(i),mass(-i)) for i in range(1,n+1))
    assert score >= Fraction(6,5)
    return len(small), score


def gap_solve(blocks, n, seeds=()):
    counts = Counter(g for g,_,_,_ in blocks)
    known = list(seeds)
    epochs = 0
    n_right = max(abs(x) for b in blocks for x in b[2:])
    while True:
        w = strict_model(n,small_sets(known))
        if w is None:
            return 'dual', dual_certificate(n,known), epochs
        epochs += 1
        high = {i for i in counts if abs(w[i-1]-Fraction(1,2)) >= Fraction(1,10)}
        low = set(counts)-high
        horn = sum(counts[i] for i in high) >= sum(counts[i] for i in low)
        retained = high if horn else low
        part = [b for b in blocks if b[0] in retained]
        forced, binaries = set(), set()
        while True:
            if horn:
                guards = sum(int(i in forced if w[i-1] >= Fraction(3,5) else -i not in forced)
                             << (i-1) for i in retained)
            else:
                model = two_sat(n,binaries)
                if model is None:
                    return 'refute',None,epochs
                guards = sum(1 << (i-1) for i in model)
            c, right_clauses = separation(part,guards)
            if c is None:
                right_model = two_sat(n_right,right_clauses)
                assert right_model is not None
                rights = sum(1 << (u-1) for u in right_model)
                assert raw_loss(part,guards,rights) == 0
                for i in set(counts)-retained:
                    rows = [row for row in blocks if row[0] == i]
                    flipped = guards ^ (1 << (i-1))
                    if raw_loss(rows,flipped,rights) < raw_loss(rows,guards,rights):
                        guards = flipped
                failed = raw_loss(blocks,guards,rights)
                assert 4*failed <= len(blocks)
                return 'word',failed,epochs
            pos = [l for l in c if (w[abs(l)-1] if l > 0 else 1-w[abs(l)-1]) >= Fraction(3,5)]
            violation = len(pos) > 1 if horn else len(c) > 2
            if violation:
                old = set(small_sets(known))
                known.append(c)
                def original_weight(s):
                    return sum(w[l-1] if l > 0 else 1-w[-l-1] for l in s)
                assert any(original_weight(s) >= Fraction(6,5) for s in set(small_sets([c]))-old)
                break
            if horn and pos:
                assert pos[0] not in forced
                forced.add(pos[0])
            elif horn or not c:
                return 'refute',None,epochs
            else:
                binaries.add(c if len(c) == 2 else (c[0], c[0]))


def gap_controls():
    # The one-link three-stream example is precisely on the 6/5 face.
    endpoint = [(1,3,5),(-2,-4,-6),(-1,2),(-3,4),(-5,6)]
    family = cycle_compile(endpoint)
    result, certificate, _ = gap_solve(family,6,endpoint)
    assert result == 'dual' and certificate == (5,Fraction(6,5))
    rng = Random(8937)
    outcomes = Counter()
    epochs = 0
    for _ in range(32):
        n = rng.randint(3,6)
        source = [tuple(rng.choice((-1,1))*x for x in sorted(rng.sample(range(1,n+1),3)))
                  for _ in range(rng.randint(3,20))]
        out, info, steps = gap_solve(cycle_compile(source),n)
        outcomes[out] += 1
        epochs += steps
        if out == 'refute':
            assert not any(all(any(truth(l,y) for l in c) for c in source) for y in range(1<<n))
    return certificate,dict(outcomes),epochs


def margin_controls():
    tests = 0
    for length in range(1,13):
        n = 3*(length+1)
        streams = [list(range(1+a*(length+1), 1+(a+1)*(length+1))) for a in range(3)]
        source = [tuple(s[0] for s in streams),tuple(-s[-1] for s in streams)]
        source.extend((-s[j],s[j+1]) for s in streams for j in range(length))
        t = Fraction(1,n-1)
        weights = {s[j]:(1+t)/3+j*t for s in streams for j in range(length+1)}
        assert all(sum(weights[l] if l > 0 else 1-weights[-l] for l in c) == 1+t
                   for c in source)
        counts = Counter(l for c in source for l in c)
        assert sum(Fraction(min(counts[i],counts[-i]),len(source))
                   for i in range(1,n+1)) == 1+t
        blocks = cycle_compile(source)
        nr = max(abs(x) for b in blocks for x in b[2:])
        for c in source:
            partial = {abs(l):int(l < 0) for l in c}
            assert oracle(blocks,nr,partial)
            for i in partial:
                assert not oracle(blocks,nr,{j:v for j,v in partial.items() if j != i})
            tests += 1
    return tests


def diamonds(k):
    spine = list(range(k+1))
    graph = []
    branches = []
    for j in range(k):
        alternatives = []
        for v in (k+1+2*j,k+2+2*j):
            alternatives.append((len(graph)+1,len(graph)+2))
            graph.extend([(spine[j],v),(v,spine[j+1])])
        branches.append(alternatives)
    graph.append((spine[0],spine[-1]))
    nsite = max(v for e in graph for v in e)+1
    nedge = len(graph)
    anchor = 2*nsite+1
    blocks = []
    for i, (u,v) in enumerate(graph, start=1):
        blocks.extend([(i,1,1+u,1+v),(i,1,-(1+nsite+u),-(1+nsite+v))])
    blocks.extend([(nedge+1,1,anchor,1),(nedge+2,1,-anchor,-(1+nsite))])
    # Any two printed scopes intersect on at most one variable, counting
    # disjoint left and right namespaces separately.
    scopes = [{('left',g),('right',abs(x)),('right',abs(y))} for g,_,x,y in blocks]
    assert all(len(a & b) <= 1 for a,b in combinations(scopes,2))
    return blocks, graph, branches, anchor


def rooted_conflict(graph, partial):
    stems = [len(graph)+1,len(graph)+2]
    if not all(partial.get(i) == 1 for i in stems):
        return False
    reach = {0}
    changed = True
    while changed:
        old = len(reach)
        for i,(u,v) in enumerate(graph,start=1):
            if partial.get(i) == 1 and (u in reach or v in reach):
                reach.update((u,v))
        changed = len(reach) != old
    return any(partial.get(i) == 0 and u in reach and v in reach
               for i,(u,v) in enumerate(graph,start=1))


def oracle(blocks, n_right, partial):
    left = sum(1 << (i-1) for i,b in partial.items() if b)
    _, binary_clauses = binary(blocks, left, partial)
    return two_sat(n_right,binary_clauses) is None


def diamond_controls():
    blocks, graph, _, right = diamonds(1)
    tested = 0
    for values in product((None,0,1),repeat=len(graph)+2):
        partial = {i:b for i,b in enumerate(values,start=1) if b is not None}
        assert oracle(blocks,right,partial) == rooted_conflict(graph,partial)
        tested += 1
    paths = repairs = 0
    for k in range(2,8):
        blocks, graph, directions, right = diamonds(k)
        end = len(graph)
        for picks in product(range(2),repeat=k):
            p = {i:1 for opts,b in zip(directions,picks) for i in opts[b]}
            p.update({end:0,end+1:1,end+2:1})
            assert oracle(blocks,right,p) and rooted_conflict(graph,p)
            paths += 1
            for i in p:
                assert not oracle(blocks,right,{j:v for j,v in p.items() if j != i})
                repairs += 1
    return tested,paths,repairs


if __name__ == '__main__':
    outcomes,calls,resets,qhorn,dual = class_controls()
    certificate,gaps,epochs = gap_controls()
    margins = margin_controls()
    partials,paths,repairs = diamond_controls()
    print(f'{sum(outcomes.values())} native inputs, including {qhorn} q-Horn families; '
          f'{calls} full queries, {resets} weighting resets, outputs {dict(outcomes)}')
    print(f'Satisfiable strict q-Horn separation; four-conflict dual score {dual}')
    print(f'Constant-gap decoder: {gaps} over {epochs} partitions; '
          f'{certificate[0]} checkable conflicts have dual score {certificate[1]}')
    print(f'{margins} native chain conflicts and deletions, exact primal/dual margin 1/(n-1)')
    print(f'{partials} exact partial cube comparisons; {paths} minimal diamond conflicts '
          f'and {repairs} single-guard deletions')
