"""Check literal-controlled spanning trees and the corresponding physical Hamilton cycles."""

from collections import Counter
from itertools import combinations, product

from face_score_rank import truncate
from prescribed_planar_hamilton_edges import components, edge


def root_network():
    faces = list(combinations(range(4), 3))
    # Query 0 receives from 1. A true answer reaches root 2. A false answer returns via 3.
    return faces, {1: 0, 3: 1}, (0, 1, 2, 3)


def formula_network(formula):
    faces, fixed, initial = root_network()
    pending, tests = [(initial, formula)], {}
    while pending:
        (v, incoming, yes, no), node = pending.pop()
        if isinstance(node, int):
            tests[v] = (node, yes, no)
            continue
        op, left, right = node
        assert op in ('and', 'or')
        first = max(max(f) for f in faces) + 1
        port = dict(zip(sorted((incoming, yes, no)), range(first, first+3)))
        faces = truncate(faces, v)
        for u, w in list(fixed.items()):
            if w == v:
                fixed[u] = port[u]
        for u, (bit, t, f) in list(tests.items()):
            tests[u] = (bit, port[u] if t == v else t, port[u] if f == v else f)
        for j, ((u, a, t, f), other) in enumerate(pending):
            pending[j] = ((u, *(port[u] if w == v else w for w in (a, t, f))), other)
        through, short = (yes, no) if op == 'and' else (no, yes)
        a, b, m = port[incoming], port[through], port[short]
        fixed[m] = short
        left_q = (a, incoming, b, m) if op == 'and' else (a, incoming, m, b)
        right_q = (b, a, through, m) if op == 'and' else (b, a, m, through)
        pending.extend([(left_q, left), (right_q, right)])
    return faces, fixed, tests


def physical_mesh(faces):
    # A flag is a vertex of the square replacing a medial crossing.
    from collections import defaultdict
    sides = defaultdict(list)
    exterior = []
    for f, face in enumerate(faces):
        for i, u in enumerate(face):
            before, after = edge(u, face[i-1]), edge(u, face[(i+1) % len(face)])
            exterior.append(((u,before,f),(u,after,f)))
            sides[after].append(f)
    squares = {}
    for e, (f, g) in sides.items():
        u, v = e
        around_vertex = [((u,e,f),(u,e,g)), ((v,e,f),(v,e,g))]
        along_edge = [((u,e,f),(v,e,f)), ((u,e,g),(v,e,g))]
        squares[e] = (around_vertex, along_edge)
    return exterior, squares


def evaluate(formula, bits):
    if isinstance(formula, int):
        return bits[abs(formula)-1] == (formula > 0)
    op, left, right = formula
    a, b = evaluate(left,bits), evaluate(right,bits)
    return a and b if op == 'and' else a or b


def formula_rows(formula, width):
    faces, fixed, tests = formula_network(formula)
    exterior, squares = physical_mesh(faces)
    sites = {u for e in squares for u in e}
    flags = {flag for pair in exterior for flag in pair}
    assert len(flags) == 4*len(squares)
    graph = [*exterior, *(p for two in squares.values() for pair in two for p in pair)]
    assert set(Counter(v for e in graph for v in e).values()) == {3}
    assert len(graph) == len({frozenset(p) for p in graph})
    outcomes, words = [], {}
    for bits in product(range(2), repeat=width):
        selected = {edge(u,v) for u,v in fixed.items()}
        for u,(literal,t,f) in tests.items():
            selected.add(edge(u, t if evaluate(literal,bits) else f))
        assert len(selected) == len(sites)-1
        k = len(components(sites, selected))
        route = exterior + [pair for e,two in squares.items() for pair in two[e in selected]]
        matching = frozenset(frozenset(pair) for e,two in squares.items() for pair in two[e not in selected])
        assert len({v for p in matching for v in p}) == 2*len(matching) == len(flags)
        loops = len(components(flags,route))
        assert loops == 2*k-1
        assert loops == (1 if evaluate(formula,bits) else 3)
        outcomes.append(loops)
        words[bits] = matching
    zero = (0,)*width
    deltas = [words[tuple(int(i==j) for j in range(width))] ^ words[zero] for i in range(width)]
    for bits,actual in words.items():
        predicted = words[zero]
        for bit, delta in zip(bits,deltas):
            if bit:
                predicted = predicted ^ delta
        assert actual == predicted
    return len(flags), Counter(outcomes)


def join(op, children):
    if len(children) == 1:
        return children[0]
    mid = len(children)//2
    return op, join(op,children[:mid]), join(op,children[mid:])


def negate(f):
    if isinstance(f,int):
        return -f
    op, a, b = f
    return ('or' if op == 'and' else 'and', negate(a), negate(b))


def xor(a,b):
    return 'or', ('and', a, negate(b)), ('and', negate(a), b)


def read_twice(clauses):
    occurrences = {}
    pieces = []
    index = 0
    for clause in clauses:
        labels = []
        for literal in clause:
            index += 1
            labels.append(index)
            occurrences.setdefault(literal,[]).append(-index)
        pieces.append(join('or',labels))
    for v in {abs(i) for i in occurrences}:
        if v in occurrences and -v in occurrences:
            pieces.append(('or',join('and',occurrences[v]),join('and',occurrences[-v])))
    return join('and',pieces),index


def largest_flat(values, n):
    spaces = {frozenset([0])}
    for v in range(1,1<<n):
        spaces |= {s | {x^v for x in s} for s in spaces if v not in s}
    return max(len(s) for s in spaces if any(all(x^a in values for x in s) for a in values))


def span(vectors):
    result = {0}
    for v in vectors:
        result |= {x ^ v for x in result}
    return result


def basis(vectors):
    pivots = {}
    for v in sorted(vectors):
        for bit in sorted(pivots, reverse=True):
            if v & (1 << bit):
                v ^= pivots[bit]
        if v:
            pivots[v.bit_length()-1] = v
    return tuple(pivots.values())


def interface_control(formula, normals, d):
    """Form the small truth tables by conditioning only on child boundary spaces."""
    from fractions import Fraction
    leaves, children = {}, {}

    def collect(f, path=()):
        if isinstance(f,int):
            leaves[path] = f
        else:
            children[path] = f[0]
            collect(f[1], path+(0,))
            collect(f[2], path+(1,))
    collect(formula)

    boundary, tables = {}, {}
    for path in sorted((*leaves, *children), key=len, reverse=True):
        inside = {i for i in leaves if i[:len(path)] == path}
        outside = set(leaves) - inside
        def support(paths):
            return span(normals[abs(leaves[i])-1] for i in paths)
        B = basis(support(inside) & support(outside))
        boundary[path] = B
        def pattern(z, forms):
            return tuple((v & z).bit_count() % 2 for v in forms)
        def extend(w, values, old):
            # Recover the restriction to an arbitrary boundary basis from values on W.
            linear = {0: 0}
            for v, bit in zip(w, values):
                linear.update({k^v: a^bit for k,a in list(linear.items())})
            return tuple(linear[v] for v in old)
        table = {}
        if path in leaves:
            literal = leaves[path]
            normal = normals[abs(literal)-1]
            for values in product(range(2), repeat=len(B)):
                if normal in span(B):
                    truth, = extend(B, values, [normal])
                    table[values] = Fraction(truth ^ (literal < 0))
                else:
                    table[values] = Fraction(1,2)
        else:
            l, r = path+(0,), path+(1,)
            w = basis(boundary[l]+boundary[r])
            for values in product(range(2), repeat=len(w)):
                lval = tables[l][extend(w,values,boundary[l])]
                rval = tables[r][extend(w,values,boundary[r])]
                success = lval*rval if children[path] == 'and' else 1-(1-lval)*(1-rval)
                key = extend(w,values,B)
                table[key] = table.get(key,0) + success/Fraction(1 << (len(w)-len(B)))
        checks = {}
        for z in range(1<<d):
            f = formula
            for side in path:
                f = f[side+1]
            key = pattern(z,B)
            total, passed = checks.get(key,(0,0))
            checks[key] = total+1, passed+evaluate(f, pattern(z,normals))
        assert table == {key:Fraction(passed,total) for key,(total,passed) in checks.items()}
        tables[path] = table
    return max(map(len,boundary.values())), tables[()][()]


if __name__ == '__main__':
    for f,n in [(('and',1,-2),2), (('or', ('and',1,-2),('and',-1,3)),3),
                (xor(('and',1,2),('and',3,4)),4)]:
        print('physical formula size and circuit counts',formula_rows(f,n))
    for clauses in [[(1,2),(-1,2)], [(1,),(-1,)], [(1,-2),(2,),(-1,-2)]]:
        f,n = read_twice(clauses)
        original = join('and',[join('or',list(c)) for c in clauses])
        sat = any(evaluate(original,w) for w in product(range(2),repeat=max(abs(i) for c in clauses for i in c)))
        count = formula_rows(f,n)[1][1]
        assert bool(count) == sat
        print('read-twice SAT image',n,sat,count)
    for m in (1,2,3):
        good = {v for v in range(1<<(2*m)) if ((v >> m) & v).bit_count()%2}
        assert len(good) == (4**m - 2**m)//2
        assert largest_flat(good,2*m) == 2**(m-1)
        assert largest_flat(set(range(1<<(2*m)))-good,2*m) == 2**m
        print('quadratic bits, solutions, maximum all-good flat',2*m,len(good),2**(m-1))
    f = ('and', ('or',1,-2), xor(3,4))
    for normals in [(1,2,4,8),(3,5,6,12),(5,5,12,0),(15,6,10,9)]:
        print('shared parity width and exact probability', interface_control(f,normals,4))
