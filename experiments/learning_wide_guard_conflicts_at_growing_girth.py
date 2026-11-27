"""Seed-free exact literal balancing and canonical affine pullback controls."""

from collections import Counter, defaultdict, deque
from fractions import Fraction
from itertools import product

from learning_guard_clauses_from_raw_implications import binary, bit, conflict, raw_loss
from q_horn_certificates_across_guard_buckets import as_word, brute_right_oracle
from q_horn_guard_conflicts_and_rooted_right_components import smt_sum, z3_query
from three_hole_augmentations import two_sat


def cycles(clauses):
    """Each proper private signed right cycle forbids exactly its activation word."""
    blocks = []
    start = 1
    for c in clauses:
        for j,l in enumerate(c):
            u = start+j
            v = start+(j+1) % len(c)
            blocks.append((abs(l), int(l < 0), u, -v if j+1 == len(c) else v))
        start += len(c)
    return blocks


def native_query(blocks, pins, free, x):
    guards = as_word(i for i,b in pins.items() if b) | as_word(
        i for j,i in enumerate(free) if x >> j & 1)
    nr = max(abs(l) for row in blocks for l in row[2:])
    def try_set(selected):
        _, clauses = binary(blocks,guards,pins.keys() | selected)
        return two_sat(nr,clauses)
    selected = set(free)
    right = try_set(selected)
    if right is not None:
        rights = as_word(right)
        assert raw_loss(blocks,guards,rights) == 0
        return 'word',(guards,rights)
    for i in reversed(sorted(free)):
        if try_set(selected-{i}) is None:
            selected.remove(i)
    clause = tuple((-1 if bit(guards,i) else 1)*i for i in sorted(selected))
    assert all(try_set(selected-{i}) is not None for i in selected)
    return ('clause',clause) if clause else ('refute',pins)


def direction(n, clauses):
    # This finite control solves the collected LP exactly. The proof specifies
    # central ellipsoid cuts for the polynomial bound on the number of queries.
    if not clauses:
        return [Fraction(0)]*n
    names = [s+str(i) for i in range(n) for s in ('p','m')]
    lines = [line for name in names for line in (f'(declare-const {name} Real)',
                                                  f'(assert (>= {name} 0))')]
    for c in clauses:
        pos = [f'p{l-1}' if l > 0 else f'm{-l-1}' for l in c]
        neg = [f'm{l-1}' if l > 0 else f'p{-l-1}' for l in c]
        lines.append(f'(assert (>= (- {smt_sum(pos)} {smt_sum(neg)}) 1))')
    model = z3_query(lines,names)
    if model is None:
        return None
    theta = [model[f'p{i}']-model[f'm{i}'] for i in range(n)]
    # Symmetric columns have the same coefficient in every past cut.
    classes = defaultdict(list)
    for i in range(1,n+1):
        classes[tuple(int(i in c)-int(-i in c) for c in clauses)].append(i-1)
    for group in classes.values():
        mean = sum(theta[i] for i in group)/len(group)
        for i in group:
            theta[i] = mean
    assert all(sum((1 if l>0 else -1)*theta[abs(l)-1] for l in c)>=1 for c in clauses)
    return theta


def certificate(n, clauses):
    names = [f'a{j}' for j in range(len(clauses))]
    lines = [line for p in names for line in (f'(declare-const {p} Real)',
                                               f'(assert (>= {p} 0))')]
    lines.append(f'(assert (= {smt_sum(names)} 1))')
    for i in range(1,n+1):
        plus = smt_sum(p for p,c in zip(names,clauses) if i in c)
        minus = smt_sum(p for p,c in zip(names,clauses) if -i in c)
        lines.append(f'(assert (= {plus} {minus}))')
    result = z3_query(lines,names)
    assert result
    law = {c:result[p] for p,c in zip(names,clauses) if result[p]}
    assert min(law.values()) > 0 and sum(law.values()) == 1
    pos = [sum(p for c,p in law.items() if i in c) for i in range(1,n+1)]
    neg = [sum(p for c,p in law.items() if -i in c) for i in range(1,n+1)]
    assert pos == neg and 2*sum(pos) == sum(len(c)*p for c,p in law.items())
    return law


def search(n, oracle):
    seen = []
    while True:
        theta = direction(n,seen)
        if theta is None:
            law = certificate(n,seen)
            assert len(law) <= n+1  # The small controls attain a basic solution.
            return 'balance',law
        x = as_word(i for i,t in enumerate(theta,1) if t > 0)
        kind, out = oracle(x)
        if kind != 'clause':
            return kind,out
        assert out and out not in seen and all(bit(x,abs(l)) == (l < 0) for l in out)
        assert sum((1 if l>0 else -1)*theta[abs(l)-1] for l in out) <= 0
        seen.append(out)


def native_controls():
    calls = 0
    scores = []
    for k in (3,4,7,16):
        a = tuple(range(1,k+1))
        b = tuple(-i for i in a)
        blocks = cycles([a,b])
        if k <= 4:
            brute = brute_right_oracle(blocks)
            for ternary in product((None,0,1),repeat=k):
                pins = {i:v for i,v in enumerate(ternary,1) if v is not None}
                assert brute(pins) == (len(pins)<k or len(set(pins.values()))>1)
                calls += 1
        kind, law = search(k,lambda x: native_query(blocks,{},a,x))
        assert kind == 'balance' and law == {a:Fraction(1,2),b:Fraction(1,2)}
        scores.append(Fraction(k,2))
        assert native_query(blocks,dict.fromkeys(a,0),[],0)[0] == 'refute'
        assert native_query(blocks,{1:1},list(a[1:]),0)[0] == 'word'
    return calls,scores


def incidence_girth(colors):
    graph = defaultdict(set)
    m = len(colors)
    for i,c in enumerate(colors):
        block = ('b',i)
        for v in [('r',i),('r',(i+1)%m),('l',c)]:
            graph[block].add(v)
            graph[v].add(block)
    best = 2*m
    for root in graph:
        dist = {root:0}
        queue = deque([(root,None)])
        while queue:
            u, parent = queue.popleft()
            for v in graph[u]:
                if v not in dist:
                    dist[v] = dist[u]+1
                    queue.append((v,u))
                elif v != parent:
                    best = min(best,dist[u]+dist[v]+1)
    return best


def affine_controls():
    # Physical guards 1,2,3 all copy bit 0; the third cycle is a wiring-only
    # physical contradiction. Guards 4,5,6 are an invertible map of the others.
    source_rows = [(1,2,3),(4,5,6),(-1,2,3),(-4,-5,-6)]
    blocks = cycles(source_rows)
    functions = [1,1,1,14,4,8]
    def guards(w):
        return as_word(i for i,mask in enumerate(functions,1) if (mask&w).bit_count()%2)
    def query_physical(w):
        return native_query(blocks,{},range(1,7),guards(w))
    def in_flat(w,c):
        return all(bit(guards(w),abs(l)) == (l<0) for l in c)
    assert not any(in_flat(w,(-1,2,3)) for w in range(16))
    exact = {w for w in range(16) if query_physical(w)[0]=='word'}
    assert exact
    offset = 0
    basis = [1,2,4,8]
    cuts, forced = [], []
    while True:
        def source_word(y):
            w = offset
            for j,v in enumerate(basis):
                if y>>j & 1:
                    w ^= v
            return w
        def oracle(y):
            w = source_word(y)
            kind, c = query_physical(w)
            if kind == 'word':
                assert w in exact
                return 'word',w
            assert kind == 'clause' and in_flat(w,c)
            graph,_ = binary(blocks,guards(w),{abs(l) for l in c})
            proof = conflict(graph,{abs(x) for row in blocks for x in row[2:]})
            assert proof
            original_tests = {source_rows[j//3] for j in proof if j//3 != 2}
            for ww in range(16):
                if in_flat(ww,c):
                    assert any(in_flat(ww,test) for test in original_tests)
            rows = []
            for l in c:
                mask = functions[abs(l)-1]
                coefficients = sum(((mask&v).bit_count()%2)<<j for j,v in enumerate(basis))
                value = int(l<0) ^ ((mask&offset).bit_count()%2)
                assert (coefficients&y).bit_count()%2 == value
                if coefficients:
                    rows.append((coefficients,value))
            if not rows:
                assert not exact & {source_word(a) for a in range(1 << len(basis))}
                return 'refute',c
            if len({u for u,_ in rows}) == 1:
                u,b = rows[0]
                return 'equation',(u,b^1)
            used = 0
            for u,_ in rows:
                used |= u
            D = tuple((-i if bit(y,i) else i) for i in range(1,len(basis)+1)
                      if bit(used,i))
            for yy in range(1 << len(basis)):
                if (yy^y)&used == 0:
                    assert in_flat(source_word(yy),c) and source_word(yy) not in exact
            cuts.append((c,D))
            return 'clause',D
        kind, out = search(len(basis),oracle)
        if kind != 'equation':
            assert kind == 'balance' and len(out)==2
            break
        row, target_bit = out
        forced.append(out)
        p = (row & -row).bit_length()-1
        pivot = basis[p]
        if target_bit:
            offset ^= pivot
        basis = [v ^ (pivot if row>>j & 1 else 0) for j,v in enumerate(basis) if j!=p]
        assert exact <= {source_word(y) for y in range(1 << len(basis))}
    assert forced == [(1,1)]
    assert {c for c,D in cuts} == {(4,5,6),(-4,-5,-6)}
    assert [len(D) for c,D in cuts] == [3,3]
    return len(exact),len(out)


if __name__ == '__main__':
    count,scores = native_controls()
    colorings = 0
    for m in range(3,8):
        for row in product(range(3),repeat=m-1):
            colors = (0,)+row
            assert incidence_girth(colors) <= 2*len(set(colors))+2
            colorings += 1
    exact,rank_records = affine_controls()
    print(f'{count} full and partial raw tables; native balanced scores {list(map(str,scores))}.')
    print(f'{colorings} cycle colorings satisfy the width bound.')
    print(f'Canonical search: {exact} exact original words survive one affine restriction; '
          f'{rank_records} balanced, nonempty rank-three pulls; wiring-only pattern never returned.')
