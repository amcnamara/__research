"""Replace one small four-terminal piece by a checked affine relation."""
from collections import defaultdict
from itertools import product
import finding_a_cover_by_one_ternary_equation_per_square as f
from reading_overlapping_squares_of_a_ternary_transport import frames, partitions


def neighbours(data):
    endpoints = defaultdict(list)
    for v, (_, ports, _) in enumerate(data):
        for e in ports:
            endpoints[e].append(v)
    G = [set() for row in data]
    for a,b in endpoints.values():
        if a == b:
            return None
        G[a].add(b)
        G[b].add(a)
    return G


def patches(G, bound):
    # Every connected proper set of at most bound cells. Singletons are
    # genuine two-plane cells. For cubic input the boundary is counted by
    # physical link, including multiplicity, when making the table below.
    seen = {frozenset([v]) for v in range(len(G))}
    for size in range(2, min(bound+1, len(G))):
        seen = {S | {v} for S in seen for u in S for v in G[u]-S}
        for S in sorted(seen, key=sorted):
            yield S


def ports(E, data, S, e):
    used = set()
    edge = set()
    for i in S:
        P = set(data[i][1])
        edge ^= P
        used |= P
    if len(edge) != 4 or (e in used and e not in edge):
        return None
    rim = tuple(sorted(edge))
    cells = []
    for v in sorted(S):
        _, P, H = data[v]
        U = [f.compose(h, f.perm(E,u)) if j < 2 else h
             for j, (u,h) in enumerate(zip(P,H))]
        cells.append([dict(zip(P, (h.index(c) for h,c in zip(U,vals))))
                      for vals in f.STATES])
    table = {}

    def visit(j, prior):
        if j == len(cells):
            table.setdefault(tuple(prior[u] for u in rim), prior)
            return
        for step in cells[j]:
            if all(prior.get(u,x)==x for u,x in step.items()):
                visit(j+1, prior | step)

    visit(0,{})
    if len(table) != 27:
        return None
    for coeff in product((1,-1),repeat=3):
        row = (1,*coeff)
        targets = {sum(a*x for a,x in zip(row,z)) % 3 for z in table}
        if len(targets)==1:
            condition = f.total(f.L(0,-targets.pop()),*(f.L(u+1,a) for u,a in zip(rim,row)))
            return rim, table, condition
    return None


def complete(E, data, request=None, log=None, bound=4):
    G = neighbours(data)
    if G is None:
        return None
    pin = None
    if request is not None:
        pin = next(((u,x) for _,P,_ in data for u in P[2:]
                    for (x,y),i in E[u][2].items() if i==request),None)
        if pin is None:
            return None
    e = pin[0] if pin else None
    rows = list(f.port_rows(E,data))
    for S in patches(G,bound):
        cert = ports(E,data,S,e)
        if cert is None:
            continue
        rim, table, row = cert
        base, lines = f.equations([R for i,R in enumerate(rows) if i not in S])
        base.append(row)
        if pin:
            base.append(f.plus(f.L(e+1),f.L(0,-pin[1])))
        if f.solution(base) is None:
            return False
        I, steps = f.choose(base,lines)
        if log is not None:
            log.append((len(data),sorted(S),len(I),steps[0],len(steps)-1))
        if len(I) < len(data)-len(S):
            continue
        sol = f.solution(base+[lines[j] for j in I])
        assert sol is not None
        lift = table[tuple(f.value(f.L(u+1),sol) for u in rim)]
        sol = f.total(sol,*(f.L(u+1,x) for u,x in lift.items() if u not in rim))
        J = f.lift(E,data,rows,sol)
        assert request is None or request in J
        return J
    return None


def read(C, literal, log=None, *, bound=4):
    try:
        model = f.RainbowSource(C)
    except ValueError:
        return None
    rare = {
        s.sites[b.bit_length()-1] * (-1 if m & b else 1): i
        for i,(s,(b,m)) in enumerate(zip(model.source.cores, model.local))
    }
    if literal not in rare:
        return None
    chart = f.identify(model.triples, parallel=True)
    if chart is None:
        return None
    sides,E = chart
    for P in partitions(sides,E):
        count,data = frames(E,P)
        if not count:
            continue
        J = complete(E,data,rare[literal],log,bound)
        if J is False:
            return False
        if J:
            W = model.old_word(J,pay=False)
            assert W[abs(literal)] == int(literal>0)
            assert all(any(W[abs(x)]==int(x>0) for x in row) for row in C)
            return W
    return None
