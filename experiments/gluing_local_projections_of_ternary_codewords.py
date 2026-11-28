"""Exact local projection, signed gluing, residual and greedy-cover controls."""
from itertools import combinations, product

def neg(x):
    return tuple((-v) % 3 for v in x)

def total(values):
    return tuple(sum(column) % 3 for column in zip(*values))

def passing(values):
    return len(set(values)) > 1

def local(sites, row):
    vectors = [sites[abs(lit)-1] for lit in row]
    signed = [v if lit > 0 else neg(v) for v, lit in zip(vectors, row)]
    assert any(total(signed))
    words = set()
    for f in product(range(3), repeat=len(vectors[0])):
        raw = [sum(x*y for x, y in zip(f, v)) % 3 for v in vectors]
        if 0 in raw or sum(value*(1 if lit > 0 else -1) for lit,value in zip(row,raw)) % 3 == 0:
            continue
        words.add(tuple(int(value == 2) for value in raw))
    assert all(passing([bit ^ (lit < 0) for bit,lit in zip(word,row)]) for word in words)
    return words

def pair_constraints(words):
    return [(i, j, next(iter({w[i] ^ w[j] for w in words}))) for i,j in combinations(range(3), 2)
            if len({w[i] ^ w[j] for w in words}) == 1]

def glue(rows, menus, n):
    edges = [[] for _ in range(n)]
    for row, menu in zip(rows, menus):
        assert len(menu) in (2,4)
        for i,j,parity in pair_constraints(menu):
            u, v = abs(row[i])-1, abs(row[j])-1
            edges[u].append((v, parity))
            edges[v].append((u, parity))
    word = [None]*n
    for root in range(n):
        if word[root] is not None:
            continue
        word[root] = 0
        queue = [root]
        while queue:
            u = queue.pop()
            for v,p in edges[u]:
                if word[v] is None:
                    word[v] = word[u] ^ p
                    queue.append(v)
                elif word[v] != word[u] ^ p:
                    return None
    assert all(tuple(word[abs(l)-1] for l in row) in menu for row,menu in zip(rows,menus))
    return word

def local_tests():
    nonzero = [v for v in product(range(3), repeat=2) if any(v)]
    counts = {2:0,4:0}
    for vs in product(nonzero, repeat=3):
        if not any(total(vs)):
            continue
        words=local(vs,(1,2,3))
        counts[len(words)] += 1
        equations=pair_constraints(words)
        for w in product(range(2),repeat=3):
            assert (w in words) == all(w[i]^w[j]==p for i,j,p in equations)
    assert len(local([(1,0,0),(0,1,0),(0,0,1)],(1,2,3))) == 6
    return counts

def greedy(rows, order, pins=None):
    alphabet=[(1,0),(2,0),(0,1),(0,2),(1,1),(1,2),(2,1),(2,2)]
    values={} if pins is None else dict(pins)
    def complete_rows_pass():
        for row in rows:
            if all(abs(l)-1 in values for l in row):
                vs=[values[abs(l)-1] if l>0 else neg(values[abs(l)-1]) for l in row]
                if not any(total(vs)):
                    return False
        return True
    assert complete_rows_pass()
    for i in order:
        if i in values:
            continue
        for v in alphabet:
            values[i]=v
            if complete_rows_pass():
                break
        else:
            raise AssertionError('no admissible value')
    return [values[i] for i in range(len(values))]

def chart_tests():
    rows=[(2,3,4),(1,-3,-4)]
    a,b=(1,0),(1,1)
    zs=[a,a,b,b]
    assert glue(rows,[local(zs,row) for row in rows],4) is not None
    for x,y in product(range(2),repeat=2):
        assert not (passing((x,y,y)) and passing((x,1-y,1-y)))
    rows=[(1,2,3),(1,-2,-3),(4,5,6),(4,-5,-6)]
    orders=[[1,2,0,4,3,5],[1,0,2,4,5,3]]
    menus=[]
    for order in orders:
        zs=greedy(rows,order)
        current=[local(zs,row) for row in rows]
        assert glue(rows,current,6) is None
        menus.append(current)
    merged=[left | right for left,right in zip(*menus)]
    assert glue(rows,merged,6) is not None

def fano_cover():
    rows=sorted({tuple(sorted((i,j,i^j))) for i,j in combinations(range(1,8),2)})
    assert len(rows) == 7
    def fails(word, chosen):
        return sum(not passing([word[i-1] for i in row]) for row in chosen)
    assert min(fails(w,rows) for w in product(range(2),repeat=7)) == 1
    for removed in rows:
        others=[row for row in rows if row != removed]
        for values in product(range(2),repeat=3):
            assert any(fails(w,others)==0 and tuple(w[i-1] for i in removed)==values
                       for w in product(range(2),repeat=7)) == (len(set(values))==1)
    charts=[]
    for row in rows:  # All Fano rows intersect, so the square coloring is singleton here.
        for outlier in range(3):
            pins={site-1: ((2,0) if j==outlier else (1,0)) for j,site in enumerate(row)}
            charts.append(greedy(rows,range(7),pins))
    for row in rows:
        observed=set().union(*(local(z,row) for z in charts))
        assert len(observed)==6
    return len(charts)

def baseline_tests():
    all_words=set(product(range(2),repeat=3))
    labels=[(0,0,1),(0,1,0),(1,0,0)]
    cases=0
    for r in (1,2,3):
        for reps in combinations(labels,r):
            allowed=set(reps) | {tuple(1-x for x in w) for w in reps}
            if r<3:
                eqs=pair_constraints(allowed)
                factor=2 if r==2 else 1
                baseline=0
            else:
                eqs=[(i,j,1) for i,j in combinations(range(3),2)]
                factor=1
                baseline=1
            for word in all_words:
                twice_cost=factor*sum(word[i]^word[j]!=bit for i,j,bit in eqs)
                assert twice_cost-baseline==2*(word not in allowed)
                cases+=1
    return cases

if __name__=='__main__':
    print('Rank-at-most-two local menu counts:',local_tests())
    chart_tests()
    print('Both individually inconsistent charts glued after local union.')
    print('Fano plane locally covers all six patterns with',fano_cover(),'greedy charts.')
    print('Verified',baseline_tests(),'menu parity costs.')
