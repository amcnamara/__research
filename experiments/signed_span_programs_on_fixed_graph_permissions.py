"""Place graph permissions on a star forest and build signed matching span programs."""

from itertools import combinations

from odd_charge_apex_certificates import field_rank


def leaf_ports(vertices, edges):
    """One port per chosen leaf. Only the centers can be reused."""
    adj = [set() for _ in range(vertices)]
    for a,b in edges:
        if not 0 <= a < vertices or not 0 <= b < vertices or a == b:
            raise ValueError("invalid host edge")
        adj[a].add(b)
        adj[b].add(a)
    visited = set()
    result = []
    for root in range(vertices):
        if root in visited or not adj[root]:
            continue
        sides = [{root},set()]
        todo = [(root,0)]
        visited.add(root)
        for v,side in todo:
            for u in sorted(adj[v]-visited):
                visited.add(u)
                sides[1-side].add(u)
                todo.append((u,1-side))
        leaves = max(sides,key=len)
        result.extend((v,min(adj[v]-leaves)) for v in sorted(leaves))
    return result


class PermissionClique:
    """Select one option per class. A port edge decides availability of one option."""

    def __init__(self, n, classes, compatible, guarded, ports):
        if n % 2 or not classes or any(not c for c in classes):
            raise ValueError("expected an even host and nonempty classes")
        self.n = n
        self.classes = tuple(tuple(c) for c in classes)
        self.ports = tuple(ports)
        choices = tuple((g,j) for g,c in enumerate(classes) for j in range(len(c)))
        if (len(guarded) != len(self.ports) or len(set(guarded)) != len(guarded)
                or not set(guarded) <= set(choices)):
            raise ValueError("each port must guard one distinct option")
        leaves = {a for a,_ in self.ports}
        self.centers = {b for _,b in self.ports}
        if (len(leaves) != len(self.ports) or leaves & self.centers
                or not leaves | self.centers <= set(range(n))):
            raise ValueError("expected distinct leaves and disjoint centers in the host")
        count = len(classes)+len(self.centers)
        fillers = n//2-count
        if fillers < 0 or len(choices)+len(self.centers)+fillers > n:
            raise ValueError("insufficient room to pad to half-clique")
        available = iter(sorted(set(range(n))-leaves-self.centers))
        self.option = {slot:a for slot,(a,_) in zip(guarded,self.ports)}
        for slot in choices:
            if slot not in self.option:
                self.option[slot] = next(available)
        self.joined = {next(available) for _ in range(fillers)}
        base = [0]*n

        def put(a,b):
            base[a] |= 1 << b
            base[b] |= 1 << a

        for a,b in combinations(self.centers | self.joined,2):
            put(a,b)
        for slot,v in self.option.items():
            for u in self.centers | self.joined:
                put(u,v)
        for (g,i),(h,j) in combinations(choices,2):
            if g != h and compatible(classes[g][i],classes[h][j]):
                put(self.option[g,i],self.option[h,j])
        for a,b in self.ports:
            base[a] &= ~(1 << b)
            base[b] &= ~(1 << a)
        self.fixed = tuple(base)

    def graph(self, word):
        if not 0 <= word < 1 << len(self.ports):
            raise ValueError("invalid permission word")
        adj = list(self.fixed)
        for i,(a,b) in enumerate(self.ports):
            if word >> i & 1:
                adj[a] |= 1 << b
                adj[b] |= 1 << a
        return adj

    def witness(self, indices):
        if len(indices) != len(self.classes):
            raise ValueError("expected one choice per class")
        return self.centers | self.joined | {self.option[g,j] for g,j in enumerate(indices)}


def half_clique_on_ports(n, r, ports):
    """The source r/2-clique has one distinct port for each of its binomial(r,2) bits."""
    if r % 2 or r < 4:
        raise ValueError("expected an even source of side at least four")
    edges = tuple(combinations(range(r),2))
    if len(ports) != len(edges):
        raise ValueError("wrong number of ports")
    classes = [[("choose",v) for v in range(r)] for _ in range(r//2)]
    guarded = []
    for a,b in edges:
        guarded.append((len(classes),2))
        classes.append([("avoid",a),("avoid",b),("allow",None)])

    def compatible(x,y):
        kind,val = x
        other,alt = y
        if kind == "choose" and other in ("choose","avoid"):
            return val != alt
        if other == "choose" and kind == "avoid":
            return val != alt
        return True

    return PermissionClique(n,classes,compatible,guarded,ports)


def matching_switch(weights, minus_one=-1):
    """Membership in the target span is equivalent to A_X Y = I over the field."""
    n = len(weights)
    if not n or any(len(row) != n for row in weights):
        raise ValueError("expected square weights")
    dim = n**3+n*n
    rows = []
    for j in range(n):
        for k in range(n):
            copy = [0]*dim
            for i in range(n):
                constraint = (i*n+j)*n+k
                copy[constraint] = minus_one
                absent = [0]*dim
                absent[constraint] = 1
                present = absent[:]
                present[n**3+i*n+k] = weights[i][j]
                rows.extend((((i*n+j,0),absent),((i*n+j,1),present)))
            rows.append((None,copy))
    target = [0]*dim
    for i in range(n):
        target[n**3+i*n+i] = 1
    return target,rows


def in_span(program, word, prime):
    target,rows = program
    available = [vector for label,vector in rows
                 if label is None or (word >> label[0] & 1) == label[1]]
    return field_rank(available,prime) == field_rank([*available,target],prime)
