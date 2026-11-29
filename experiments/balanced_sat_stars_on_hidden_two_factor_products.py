"""Plant ordinary satisfiability while keeping a growing symplectic rank in literal full products."""

from itertools import combinations,product
from random import Random

from rounding_named_pauli_clause_measurements import lines,multiply,ordinary_loss


def balanced_roots():
    base = [(2*i,2*i+1) for i in range(30)]
    shifted = [(2*i+1,2*((i+1)%29)) for i in range(29)]+[base[-1]]
    join = base[:28]+[(56,58),(57,59)]
    triangle = [(0,2),(1,3)]+base[2:]
    return (base,shifted,join,triangle)


def pointed_lines():
    """Assign a different output point to each of the fifteen local lines."""
    old = list(lines(2))
    owners = {}
    def assign(i,visited):
        for v in old[i][:3]:
            if v not in visited:
                visited.add(v)
                if v not in owners or assign(owners[v],visited):
                    owners[v] = i
                    return True
        return False
    for i in range(len(old)):
        assert assign(i,set())
    result = []
    for v,i in owners.items():
        a,b = [u for u in old[i][:3] if u!=v]
        result.append((a,b,v))
    return result


def planted_source(factors,*,full_dictionary=False,bulk_copies=3,seed=3419):
    if factors<2 or bulk_copies<1:
        raise ValueError("need at least two factors and a positive bulk weight")
    rng = Random(seed)
    zero = (0,)*factors
    directions = {i+1:zero for i in range(60)}
    table = {}
    def axis(parts):
        a = [0]*factors
        for i,v in parts:
            a[i] = v
        return tuple(a)
    def site(a,j):
        key = (a,j)
        if key not in table:
            table[key] = len(directions)+1
            directions[table[key]] = a
        return table[key]

    skeleton = [(zero,[(a+1,b+1,0) for a,b in edges],False) for edges in balanced_roots()]
    core = []
    bulk = []
    for i in range(factors):
        for a,b,c in pointed_lines():
            core.append(tuple(axis([(i,v)]) for v in (a,b,c)))
    for i,j in combinations(range(factors),2):
        basis = (1,2,4,8)
        defining = set(product(range(1,16),repeat=2)) if full_dictionary else set(product(basis,repeat=2))
        local = list(lines(2))
        u,v,w,_ = local[(i+j)%len(local)]
        for target in range(1,16):
            context = []
            for local_line in local:
                if target in local_line[:3]:
                    a,b = [point for point in local_line[:3] if point!=target]
                    context.extend(((a,b),(b,a)))
            assert len(context)==6
            raw = []
            for a,b in context:
                left,right = axis([(i,a),(j,u)]),axis([(i,b),(j,v)])
                defining.update(((a,u),(b,v),(target,w)))
                phase = sum(multiply(s,t,2) for s,t in zip(left,right))%4
                raw.extend((site(left,k),site(right,k),phase//2) for k in range(5))
            bulk.append((axis([(i,target),(j,w)]),raw,True))
        for a,b in sorted(defining):
            core.append((axis([(i,a)]),axis([(j,b)]),axis([(i,a),(j,b)])))

    for a,b,c in core:
        phase = sum(multiply(x,y,2) for x,y in zip(a,b))%4
        edges = [(site(a,0),site(b,0),phase//2)]
        edges.extend((1+j,site(c,j),0) for j in range(29))
        skeleton.append((c,edges,False))
    skeleton += bulk*bulk_copies
    plant = {v:rng.randrange(2) for v in directions}
    clauses = []
    bulk_rows = 0
    marks = []
    for target,edges,is_bulk in skeleton:
        assert len(edges)==30 and len({v for a,b,_ in edges for v in (a,b)})==60
        for bank_flip in (0,1):
            pivot_bit = rng.randrange(2)
            template = []
            for k,(a,b,h) in enumerate(edges):
                mask = int(k>=15)^bank_flip
                relative = 1^mask^h
                if plant[a]^plant[b]^relative:
                    left = rng.randrange(2)
                else:
                    left = plant[a]^1^pivot_bit^mask
                template.append((mask,a,left,b,relative^left))
            for reverse in (0,1):
                p = len(directions)+1
                directions[p] = target
                plant[p] = pivot_bit^reverse
                bank_heads = {}
                for mask,a,alpha,b,beta in template:
                    row = ((-1)**mask*p,(-1)**(alpha^reverse)*a,(-1)**(beta^reverse)*b)
                    clauses.append(row)
                    bank_heads.setdefault(mask,row)
                marks.append(tuple(bank_heads[k] for k in (0,1)))
                bulk_rows += 30*int(is_bulk)
    assert ordinary_loss(clauses,plant)==0
    return clauses,directions,plant,marks,bulk_rows
