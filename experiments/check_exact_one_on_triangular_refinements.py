"""Replay local implications, hidden surface decisions, and the unrefined native YES words."""

from collections import Counter, defaultdict
from itertools import combinations, product
from random import Random

import z3

from exact_one_on_triangular_refinements import Refinement, anonymous_words, bipyramid, cone, torus
from four_terminals_for_pinned_plane_matchings import CubicOccurrenceCompletion
from packed_words_on_fixed_half_clique_permissions import packed_native_word
from regular_completions_on_half_clique_permissions import half_set_from_color


def direct(rows):
    n = 1+max(x for row in rows for x in row)
    bits = [z3.Bool(f'site_{j}') for j in range(n)]
    solver = z3.Solver()
    solver.add([z3.PbEq([(bits[v],1) for v in row],1) for row in rows])
    words = set()
    while solver.check() == z3.sat:
        model = solver.model()
        chosen = frozenset(i for i,b in enumerate(bits) if z3.is_true(model.eval(b,model_completion=True)))
        words.add(chosen)
        solver.add(z3.Or([bits[j] != (j in chosen) for j in range(n)]))
    assert solver.check() == z3.unsat
    return words


def renamed(rows, rng):
    size = 1+max(x for row in rows for x in row)
    names = list(range(size))
    rng.shuffle(names)
    printed = [tuple(rng.sample([names[v] for v in row],3)) for row in rows]
    rng.shuffle(printed)
    return printed, names


def local_rules():
    counts = Counter()
    positions = [(0,0),(0,1),(-1,0),(-1,1),(-1,2)]
    rows = [((i,j),(i+1,j),(i,j+1)) for i,j in positions]
    center = [(1,0),(0,1),(1,1)]
    vertices = sorted({v for row in rows for v in row})
    alternatives = set()
    for values in product(range(2),repeat=len(vertices)):
        bits = dict(zip(vertices,values))
        failed = tuple(j for j,row in enumerate(rows) if sum(bits[v] for v in row)!=1)
        if not any(bits[v] for v in center):
            assert failed
            alternatives.add(failed)
        counts["flat local assignments"] += 1
    assert all((j,) in alternatives for j in range(len(rows)))
    for sign in (1,-1):
        for sector in range(3):
            def rotate(p):
                x,y=p
                return -x-y,x

            def transform(p,n):
                for _ in range(n):
                    p=rotate(p)
                return p

            def norm(p):
                x,y=p
                return max(abs(x),abs(y),abs(x+y))

            stencil = positions+[(1,0)]
            for r in range(1,18):
                for i in range(r+1):
                    vertex = transform((sign*i,sign*(r-i)),sector)
                    turn = sector+(2 if sign==1 else 0)
                    for x,y in stencil:
                        delta = [transform(p,turn) for p in ((x,y-1),(x-1,y),(x,y))]
                        points = [(vertex[0]+a,vertex[1]+b) for a,b in delta]
                        assert all(r-1 <= norm(p) <= r+2 for p in points)
                        assert min(map(norm,points)) in range(r-1,r+2)
                        counts["located clause stencils"] += 1
    for d in (4,6,8,10,12,14,18):
        mesh = cone(d,5)
        bits = [z3.Bool(f'cone_{i}') for i in range(len(mesh.sites))]
        solver = z3.Solver()
        for j in mesh.layer(0,2):
            solver.add(z3.PbEq([(bits[v],1) for v in mesh.rows[j]],1))
        assert solver.check() == (z3.sat if d%6==0 else z3.unsat)
        counts["central cone decisions"] += 1
    return counts


def branched_torus(a,b,cuts):
    """Build a genuine two-sheet cover by swapping along disjoint equatorial slits."""
    faces, white = torus(a,b)
    parent = {}

    def root(x):
        parent.setdefault(x,x)
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    flips = {frozenset((i*b+y,(i+1)*b+y)) for y in cuts for i in (0,1)}
    edges = defaultdict(list)
    for f,face in enumerate(faces):
        for uv in combinations(face,2):
            edges[frozenset(uv)].append(f)
    for edge,(f,g) in edges.items():
        for sheet in (0,1):
            for v in edge:
                first = root((sheet,f,v))
                second = root((sheet^(edge in flips),g,v))
                parent[first] = second
    names = {}
    result = []
    for sheet in (0,1):
        for f,face in enumerate(faces):
            result.append(tuple(names.setdefault(root((sheet,f,v)),len(names)) for v in face))
    degrees = Counter(v for face in result for v in face)
    assert Counter(degrees.values())[12] == 2*len(cuts)
    assert set(degrees.values()) == {6,12}
    assert len(names)-3*len(result)//2+len(result) == -2*len(cuts)
    return result, white+[len(faces)+f for f in white]


def spherical_and_flat():
    counts = Counter()
    rng = Random(28109)
    for d in (4,6,8,10,12,18):
        faces, white = bipyramid(d)
        for k in (1,2,3,4,5,7):
            mesh = Refinement(faces,white,k)
            assert len(mesh.rows)==len(mesh.sites)==d*k*k
            for _ in range(2):
                rows,_ = renamed(mesh.rows,rng)
                words, partial, added = anonymous_words(rows)
                assert partial == 0
                assert len(words) == (3 if k==1 and d%3==0 else 0)
                if d*k*k<=200:
                    assert set(words)==direct(rows)
                    counts["independent spherical lists"] += 1
                counts["scrambled spherical rows"] += len(rows)
                counts["additional implied triples"] += added
    for a,b in ((3,3),(3,4),(4,4),(4,5),(6,6),(6,8)):
        for shear in (0,1,2):
            for k in (1,2,3,4,6):
                mesh=Refinement(*torus(a,b,shear),k)
                rows,_=renamed(mesh.rows,rng)
                words, partial, _=anonymous_words(rows)
                assert partial==0
                assert len(words)==(3 if (a*k)%3==((b+shear)*k)%3==0 else 0)
                if len(rows)<=150:
                    assert set(words)==direct(rows)
                    counts["independent periodic lists"] += 1
                counts["scrambled periodic rows"] += len(rows)
    for a,b,cuts in ((6,6,[0]),(7,6,[0]),(9,9,[0,3]),(12,12,[0,3,6])):
        for k in (2,3):
            mesh = Refinement(*branched_torus(a,b,cuts),k)
            rows,_=renamed(mesh.rows,rng)
            words, partial, _=anonymous_words(rows)
            assert partial==0 and len(words)==(3 if (a*k)%3==(b*k)%3==0 else 0)
            assert all(sum(x in s for x in row)==1 for s in words for row in rows)
            counts["branched-surface raw rows"] += len(rows)
            counts["complete branched-surface words"] += len(words)
    for n in (5,6,7,8,9,10):
        for _ in range(15):
            rows = []
            balance = Counter()
            options = list(combinations(range(n),3))
            rng.shuffle(options)
            for row in options:
                if all(balance[v] < 3 for v in row):
                    rows.append(row)
                    balance.update(row)
            words, partial, _ = anonymous_words(rows)
            if set(balance)==set(range(n)):
                truth = direct(rows)
                assert set(words) <= truth
                assert partial or set(words)==truth
                counts["arbitrary finite lists compared"] += 1
                counts["unresolved nonpromised seeds"] += partial
    return counts


def native():
    counts = Counter()
    rng = Random(625)
    for d in (6,12):
        mesh = Refinement(*bipyramid(d),1)
        rows,_ = renamed(mesh.rows,rng)
        words, partial, _=anonymous_words(rows)
        assert partial==0 and len(words)==3
        host = CubicOccurrenceCompletion(rows)
        chosen = words[1]
        colors = host.lift(chosen,rng)
        assert host.decode(colors)==set(chosen)
        factor, half = half_set_from_color(host.graph,colors)
        output,nrows,loss = packed_native_word(len(host.graph),half,factor)
        assert host.pins <= factor and output.sites>0 and loss==0
        counts["complete unrefined native words"] += 1
        counts["perfect numbered rows"] += nrows
        del output
        for k in (2,3,6):
            refined = Refinement(*bipyramid(d),k)
            inner,_ = renamed(refined.rows,rng)
            answers,remaining,_ = anonymous_words(inner)
            assert not answers and remaining==0
            counts["proved-empty refined rows"] += len(inner)
    return counts


if __name__ == '__main__':
    for test in (local_rules,spherical_and_flat,native):
        print(test.__name__,dict(test()),flush=True)
