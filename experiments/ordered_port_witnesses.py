"""Construct aggregate witnesses at the readout-rank threshold."""

from itertools import combinations
from random import Random

from prime_moment_obstruction import image
from saturated_port_cuts import affine_fiber, legal
from quadratic_pair_dichotomy import rank


def units(mask):
    while mask:
        bit = mask & -mask
        yield bit
        mask ^= bit


def remainder(pivots, word):
    for bit in sorted(pivots, reverse=True):
        if word & bit:
            word ^= pivots[bit]
    return word


def echelon(columns):
    pivots = {}
    for column in columns:
        v = remainder(pivots,column)
        if v:
            pivots[1 << (v.bit_length()-1)] = v
    return pivots


def local_constraints(indices, constraints):
    columns = [sum(bool(row & bit) << j for j,(row,_) in enumerate(constraints)) for bit in indices]
    demanded = sum(value << j for j,(_,value) in enumerate(constraints))
    answer = affine_fiber(columns, demanded)
    assert answer is not None
    base, basis = answer
    return image(indices,base), [image(indices,d) for d in basis]


def find_order(joins, blocks, threshold):
    neighbors = {i:{j for j in blocks if joins[i,j]} for i in blocks}
    remaining = set(blocks)
    result = []
    while remaining:
        start = min(remaining)
        component = {start}
        visited = set()
        while component-visited:
            v = min(component-visited)
            visited.add(v)
            component.update(neighbors[v])
        remaining -= component
        for root in sorted(component):
            if any(joins[root,j] < threshold for j in neighbors[root]):
                continue
            reverse = [root]
            reached = {root} | neighbors[root]
            while len(reverse) < len(component):
                v = next((v for v in sorted(reached-set(reverse))
                          if all(joins[v,j] >= threshold for j in neighbors[v]-reached)), None)
                if v is None:
                    break
                reverse.append(v)
                reached |= neighbors[v]
            if len(reverse) == len(component):
                result.extend(reversed(reverse))
                break
        else:
            return None
    return result


def construct(rows, groups, labels, target, auxiliary=None):
    active = [i for i in range(len(groups)) if i != auxiliary]
    if auxiliary is not None:
        assert not any(image(labels,u) for u in units(groups[auxiliary]))

    def label_basis(sites):
        return echelon(image(labels,u) for i in sites for u in units(groups[i]))

    if remainder(label_basis(active),target):
        return None
    for i in active[:]:
        trial = [j for j in active if j != i]
        if not remainder(label_basis(trial),target):
            active = trial
    if not active:
        return 0
    k = len(label_basis(active))
    joins = {(i,j):rank([rows[u.bit_length()-1] & groups[j] for u in units(groups[i])])
             for i in range(len(groups)) for j in range(len(groups))}
    if auxiliary is None:
        order = find_order(joins, active, k)
        if order is None:
            raise ValueError('no sufficient order found')
    else:
        assert all(joins[i,auxiliary] >= k for i in active)
        order = active+[auxiliary]

    size = max(labels,default=0).bit_length()
    coords = {i:list(units(groups[i])) for i in order}
    projections, label_rows, parent = {}, {}, {}
    for a,i in enumerate(order):
        suffix = order[a+1:]
        projections[i] = label_basis(suffix)
        codes = [remainder(projections[i],image(labels,u)) for u in coords[i]]
        label_rows[i] = [sum(u for u,c in zip(coords[i],codes) if c >> bit & 1)
                         for bit in range(size)]
        parent[i] = next((j for j in reversed(suffix) if joins[i,j]), None)

    selected = 0
    pending = {i:[] for i in order}
    for i in order:
        demand = remainder(projections[i],target ^ image(labels,selected))
        constraints = [(r,(demand >> j) & 1) for j,r in enumerate(label_rows[i])]
        # Past child's incident parity is the right side of its still-open equation.
        for neighbor_row in pending[i]:
            constraints.append((neighbor_row & groups[i], (neighbor_row & selected).bit_count() % 2))
        base,basis = local_constraints(coords[i],constraints)
        v = base
        j = parent[i]
        if j is not None:
            forbidden = echelon(label_rows[j] + [row & groups[j] for row in pending[j]])
            if not remainder(forbidden,image(rows,v) & groups[j]):
                direction = next(d for d in basis if remainder(forbidden,image(rows,d) & groups[j]))
                v ^= direction
            pending[j].append(image(rows,v))
        selected |= v
    assert image(labels,selected) == target and legal(rows,groups,selected)
    return selected


def instance(rng, n, b, k, mode):
    subgroups = [((1 << n)-1) << (n*i) for i in range(b)]
    rows = [0]*(n*b)
    edges = [(i,j) for i,j in combinations(range(b),2) if mode != 'sparse' or rng.randrange(2)]
    for i,j in edges:
        if mode in ('hub','extra') and j != b-1:
            # Every non-hub edge may be low-rank.
            p,v = rng.randrange(1 << n), rng.randrange(1 << n)
            block = [v if p >> a & 1 else 0 for a in range(n)]
        else:
            block = [0]*n
            while rank(block) < k:
                block = [rng.randrange(1 << n) for a in range(n)]
        for a,v in enumerate(block):
            rows[i*n+a] |= v << (j*n)
            for bit in units(v):
                rows[j*n+bit.bit_length()-1] |= 1 << (i*n+a)
    return rows, subgroups


if __name__ == '__main__':
    rng = Random(11386)
    total = 0
    stats = {}
    for k in (2,3,4,5,8,12,20):
        for mode in ('sparse','dense','hub','extra'):
            b = k+int(mode=='extra')
            rows, groups = instance(rng,k,b,k,mode)
            labels = [(1 << i) if i < k and u == 0 else 0 for i in range(b) for u in range(k)]
            extra = b-1 if mode=='extra' else None
            targets = range(1 << k) if k < 6 else [0,1,(1 << k)-1,rng.randrange(1 << k)]
            for target in targets:
                # If the hub is optional and absent from a subset, explicitly adjoining it as a
                # zero-spin-label helper would require restricting its own probe. Check the
                # pure hub-order guarantee only when it is already present in the minimal support.
                if mode=='hub' and not (target >> (k-1) & 1):
                    continue
                assert construct(rows,groups,labels,target,extra) is not None
                total += 1
                stats[mode] = stats.get(mode,0)+1
    mixed = 0
    for k in range(2,7):
        rows, groups = instance(rng,k,4,k,'dense')
        for _ in range(12):
            labels = [rng.randrange(1 << k) for _ in rows]
            target = image(labels,rng.randrange(1 << len(rows)))
            assert construct(rows,groups,labels,target) is not None
            mixed += 1
    print(total,'structured witnesses through twenty readouts',stats,';',mixed,'dense mixed-label systems')
