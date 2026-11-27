"""Single signed-defect cubic exact-cover instances and connected satisfying lifts."""

from collections import Counter, defaultdict, deque
from itertools import product, combinations
from random import Random
import shutil
import subprocess


def compile_instance(n, clauses):
    gate = n + 1
    guarded = []
    nxt = gate
    for row in clauses:
        if len(row) < 3:
            guarded.append([gate, *row])
        else:
            nxt += 1
            guarded.append([gate, row[0], nxt])
            guarded.append([-nxt, *row[1:]])
    guarded.append([-gate])
    rows = []
    values = []

    def variable(value):
        values.append(value)
        return len(values) - 1

    zero, head, b, d = [variable(x) for x in (0, 1, 0, 0)]
    rows.extend(((zero, head, b), (zero, head, d), (head, b, d)))
    indices = {}
    for i in range(1, nxt + 1):
        bit = int(i == gate)
        indices[i], indices[-i] = variable(bit), variable(1 - bit)
        rows.append((indices[i], indices[-i], zero))

    for row in guarded:
        padded = row + [row[-1]] * (3 - len(row))
        pick = next((j for j, lit in enumerate(padded) if values[indices[lit]]), 0)
        selectors = [variable(int(j == pick)) for j in range(3)]
        rows.append(tuple(selectors))
        for j, lit in enumerate(padded):
            v = variable(1 - values[selectors[j]] - values[indices[-lit]])
            rows.append((selectors[j], indices[-lit], v))
            if values[v] == -1:
                special, negative, bad_row = selectors[j], v, len(rows) - 1

    physical = []
    cubic = [[None] * 3 for _ in range(3 * len(rows))]
    places = defaultdict(list)
    for j, row in enumerate(rows):
        for copy in range(3):
            for k, x in enumerate(row):
                places[x].append((3 * j + copy, k))

    def vertex(value):
        physical.append(value)
        return len(physical) - 1

    def equate(positions):
        x = physical[positions[0]]
        assert all(physical[u] == x for u in positions)
        a, b = vertex(1 - x), vertex(0)
        cubic.extend([u, a, b] for u in positions)

    for x, incidences in places.items():
        if x == negative:
            v = vertex(-1)
            for j, k in incidences:
                cubic[j][k] = v
            continue
        if x == special:
            members = [p for p in incidences if p[0] // 3 == bad_row]
            ordinary = [p for p in incidences if p[0] // 3 != bad_row]
            index = [vertex(1) for _ in range(5)]
            for (j, k), u in zip(members + ordinary, (0, 0, 1, 2, 3, 4)):
                cubic[j][k] = index[u]
            for t in ((0, 1, 2), (1, 3, 4), (2, 3, 4)):
                equate([index[u] for u in t])
            removed = set(index[:2])
            continue
        group = []
        for j, k in incidences:
            v = vertex(values[x])
            group.append(v)
            cubic[j][k] = v
        for shift in (0, 1):
            for j in range(0, len(group), 3):
                equate([group[(j + shift + k) % len(group)] for k in range(3)])
    return cubic, physical, removed


def partition(labels, n):
    parent = list(range(n))

    def find(i):
        while i != parent[i]:
            parent[i] = parent[parent[i]]
            i = parent[i]
        return i

    for a, b in labels:
        parent[find(a)] = find(b)
    return [find(i) for i in range(n)]


def check_lift(rows, word, degree):
    n = len(rows)
    w = [(1 - x) * (degree // 2) if degree % 2 == 0 else
         1 + (1 - x) * ((degree - 3) // 2) for x in word]
    assert max(w) <= degree and min(w) >= 0
    edges = []
    edge_ids = defaultdict(list)
    truth = [int(i < w[v]) for v in range(n) for i in range(degree)]
    for j, row in enumerate(rows):
        offset = 0
        for v in row:
            target = list(range(offset, offset + w[v]))
            complementary = [i for i in range(degree) if i not in target]
            for i, z in enumerate(target + complementary):
                edge_ids[v, j].append(len(edges))
                edges.append((v * degree + i, (n + j) * degree + z))
            offset += w[v]
        assert offset == degree

    merges = 0
    while True:
        comps = partition(edges, 2 * n * degree)
        classes = sorted(set(comps))
        if len(classes) == 1:
            break
        selected = None
        for ids in edge_ids.values():
            for val in (0, 1):
                left = next((i for i in ids if comps[edges[i][0]] == classes[0]
                             and truth[edges[i][0]] == val), None)
                right = next((i for i in ids if comps[edges[i][0]] == classes[1]
                              and truth[edges[i][0]] == val), None)
                if left is not None and right is not None:
                    selected = left, right
                    break
            if selected:
                break
        assert selected
        left, right = selected
        a, b = edges[left]
        c, d = edges[right]
        edges[left], edges[right] = (a, d), (c, b)
        merges += 1
        updated = partition(edges, 2 * n * degree)
        assert len(set(updated)) == len(classes) - 1
    counts = Counter(z for a, z in edges if truth[a])
    assert all(counts[i] == 1 for i in range(n * degree, 2 * n * degree))
    assert all(len({edges[i][1] for i in ids}) == degree for ids in edge_ids.values())
    return merges


def affine_wire(rows, signed, packed):
    # Nine points, rows given by horizontal, vertical, and slope-one lines.
    lines = []
    for axis in range(3):
        for value in range(3):
            lines.append([3 * i + j for i in range(3) for j in range(3)
                          if (i, j, (i-j) % 3)[axis] == value])
    classes = [{3*i+j for i in range(3) for j in range(3) if (i+j) % 3 == z}
               for z in range(3)]
    assert all(len(c.intersection(row)) == 1 for row in lines for c in classes)
    newrows = [row[:] for row in rows]
    newword, newpack = signed[:], [int(i in packed) for i in range(len(rows))]
    for j, row in enumerate(rows):
        for k, v in enumerate(row):
            if signed[v] == -1:
                continue
            start = len(newword)
            for vector in (newword, newpack):
                chosen = classes[0] if vector[v] else classes[1]
                vector.extend(int(i in chosen) for i in range(9))
            for pos, line in enumerate(lines):
                newrows.append([v if pos == 0 and i == 0 else start+i for i in line])
            newrows[j][k] = start
    assert len(newrows) == len(newword)
    pairs = [tuple(sorted(p)) for row in newrows for p in combinations(row, 2)]
    assert len(pairs) == len(set(pairs))
    assert Counter(v for row in newrows for v in row) == Counter({i:3 for i in range(len(newrows))})
    assert newword.count(-1) == 1 and all(sum(newword[i] for i in row) == 1 for row in newrows)
    coverage = [sum(newpack[i] for i in row) for row in newrows]
    assert max(coverage) == 1 and coverage.count(0) == 3
    return len(newrows)


def voltage_controls():
    def inverse(x):
        a,b,c,d=x
        return (d,-b,-c,a)

    def multiply(x,y,m):
        a,b,c,d=x
        e,f,g,h=y
        return tuple(t % m for t in (a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h))

    unit=(1,0,0,1)
    girths=[]
    for modulus in (8,16,32,64,128,256):
        labels={}
        for v,w in product(range(3),range(3)):
            i=2*(v-1)+w-1
            # A^i B A^-i over Z.
            z=unit if v==0 or w==0 else (1+4*i,-8*i*i,2,1-4*i)
            labels[v,w+3]=z
            labels[w+3,v]=inverse(z)
        best=10**6
        for root in range(6):
            dist={(root,unit):0}
            parent={(root,unit):None}
            todo=deque([(root,unit)])
            while todo:
                x=todo.popleft()
                if 2*dist[x]-1 >= best:
                    continue
                v,a=x
                for w in (range(3,6) if v<3 else range(3)):
                    y=(w,multiply(a,labels[v,w],modulus))
                    if y not in dist:
                        dist[y]=1+dist[x]
                        parent[y]=x
                        todo.append(y)
                    elif parent[x]!=y and parent[y]!=x:
                        best=min(best,1+dist[x]+dist[y])
        girths.append(best)
    assert girths==sorted(girths) and girths[-1]>=6
    return girths


def direct_cnf(n, clauses):
    return any(all(any(x[abs(t) - 1] == (t > 0) for t in c) for c in clauses)
               for x in product((0, 1), repeat=n))


def solver_comparison(cases):
    solver = shutil.which("z3")
    if not solver:
        return 0
    lines = ["(set-logic QF_UF)"]
    target = []
    for cubic, expected in cases:
        lines.append("(push)")
        for i in range(len(cubic)):
            lines.append(f"(declare-const x{i} Bool)")
        for row in cubic:
            a, b, c = (f"x{i}" for i in row)
            lines.append(f"(assert (or {a} {b} {c}))")
            for u, v in ((a, b), (a, c), (b, c)):
                lines.append(f"(assert (not (and {u} {v})))")
        lines.extend(("(check-sat)", "(pop)"))
        target.append("sat" if expected else "unsat")
    run = subprocess.run([solver, "-in", "-smt2"], input="\n".join(lines), text=True,
                         capture_output=True, check=True, timeout=20)
    assert run.stdout.split() == target
    return len(target)


def main():
    rng = Random(32001)
    instances = [(0, []), (0, [[]]), (1, [[1], [-1]]), (2, [[1, 2], [-1], [-2]])]
    for _ in range(8):
        n = rng.randint(2, 4)
        clauses = [[rng.choice((-1, 1)) * rng.randint(1, n) for _ in range(rng.randint(1, 3))]
                   for _ in range(rng.randint(2, 6))]
        instances.append((n, clauses))
    samples = []
    merged = lifts = row_count = wire_rows = 0
    for n, clauses in instances:
        rows, signed, removed = compile_instance(n, clauses)
        assert len(rows) == len(signed) and all(len(set(r)) == 3 for r in rows)
        assert Counter(v for r in rows for v in r) == Counter({i: 3 for i in range(len(rows))})
        assert set(signed) == {-1, 0, 1} and signed.count(-1) == 1
        assert all(sum(signed[v] for v in r) == 1 for r in rows)
        packed = [v for v, x in enumerate(signed) if x == 1 and v not in removed]
        used = set(packed)
        sizes = [len(used.intersection(r)) for r in rows]
        assert max(sizes) == 1 and sizes.count(0) == 3 and len(packed) * 3 + 3 == len(rows)
        for k in range(2, 8):
            merged += check_lift(rows, signed, k)
            lifts += 1
        if len(samples) < 2:
            wire_rows += affine_wire(rows, signed, used)
        samples.append((rows, direct_cnf(n, clauses)))
        row_count += len(rows)
    tests = solver_comparison(samples)
    print(f"{len(samples)} signed cubic instances with {row_count} rows, {tests} independent SAT comparisons, "
          f"{lifts} satisfying connected lifts of degrees 2 through 7, {merged} component merges, "
          f"{wire_rows} simple linear recompiled rows, voltage girths {voltage_controls()}")


if __name__ == "__main__":
    main()
