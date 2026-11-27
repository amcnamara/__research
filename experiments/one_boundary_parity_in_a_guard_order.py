"""Feasible terminal paths, rational interpolation and two-mode messages."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from random import Random


def words(n):
    return product((0, 1), repeat=n)


def sat(w, clause):
    return any(w[i] == b for i, b in clause)


def direct_path(formula, n):
    graph = {}
    node = label = 0
    def edge(u, v, key):
        graph.setdefault(u, []).append((v, key))
        graph.setdefault(v, []).append((u, key))
    stages = [[[], []] for _ in range(n)] + [[[] for _ in c] for c in formula]
    for j,c in enumerate(formula):
        for pos,(i,b) in enumerate(c):
            stages[i][1-b].append((label, 0))
            stages[n+j][pos].append((label, 1))
            label += 1
    current = 0
    for routes in stages:
        entry, exit_node = node+1,node+2
        node += 2
        edge(current, entry, None)
        for key_list in routes:
            previous = entry
            for key in [None] + key_list:
                node += 1
                edge(previous, node, key)
                previous = node
            edge(previous, exit_node, None)
        current = exit_node
    def visit(v, visited, choice):
        if v == current:
            return True
        for u, key in graph[v]:
            if u in visited or (key and (key[0],1-key[1]) in choice):
                continue
            if visit(u, visited | {u}, choice | ({key} if key else set())):
                return True
        return False
    return visit(0, {0}, set())


def reliability(formula, n, j):
    # Enumerate intact/open route statuses, retaining integer edge-setting counts.
    ways = 0
    for w in words(n):
        count = 1
        for c in formula:
            subtotal = 0
            for status in words(len(c)):
                if any(opened and w[i]==b for opened,(i,b) in zip(status,c)):
                    subtotal += ((1<<j)-1)**(len(c)-sum(status))
            count *= subtotal
        ways += count
    return F(ways, 1<<(n + j*sum(map(len,formula)) + len(formula)-1))


def interpolate_at_one(points):
    total = F(0)
    for x,y in points:
        term = y
        for z,_ in points:
            if x != z:
                term *= (1-z)/(x-z)
        total += term
    return total


def control():
    rng = Random(9783)
    yes = no = recovered = 0
    forms = [[[(0,0)],[(0,1)]], [[(0,1),(1,1)],[(2,1)]]]
    for _ in range(70):
        forms.append([[(i,rng.randrange(2)) for i in rng.sample(range(3),rng.randint(1,3))]
                      for j in range(rng.randint(1,4))])
    for f in forms:
        models = sum(all(sat(w,c) for c in f) for w in words(3))
        assert direct_path(f, 3) == bool(models)
        if models: yes += 1
        else: no += 1
        points = [(F(1,1<<j), reliability(f,3,j) * (1<<(len(f)-1)))
                  for j in range(2, 2+sum(map(len,f))+1)]
        assert interpolate_at_one(points) * 8 == models
        recovered += 1
    print("Compatible-path decisions and interpolated model counts:", yes, no, recovered)


def messages():
    rng = Random(744)
    tested = 0
    for _ in range(40):
        n, m = 5, 5
        # Positive switched matching or edge at each pole.
        guards = []
        for i in range(m):
            a,b,c,d = rng.sample(range(n),4)
            guards.append(((a,b),(c,d)))
        for p in words(m):
            constraints = [g[b] for g,b in zip(guards,p)]
            labels = list(range(n))
            for a,b in constraints:
                x,y = labels[a],labels[b]
                labels = [x if z==y else z for z in labels]
            connected = labels[0]==labels[-1]
            conditional = Counter()
            for y in words(n):
                if all(y[a]==y[b] for a,b in constraints):
                    conditional[y[0]^y[-1]]+=1
            for parity in (0,1):
                mean = F(sum(conditional.values()), 1<<n)
                assert F(conditional[parity], 1<<(n-1)) == mean*(1+connected*(-1)**parity)
            tested += 1
    print("Exact two-coordinate projected messages:", tested)


if __name__ == '__main__':
    control()
    messages()
