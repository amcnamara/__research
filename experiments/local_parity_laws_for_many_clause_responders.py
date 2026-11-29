"""Uniform affine local laws for repeated SAT questions, represented by parity equations over named bits."""

from collections import defaultdict


def row_basis(equations, keep=None):
    """Reduced equations. With a keep mask, eliminate outside variables and return the projected law."""
    outer={}
    inside={}
    for mask,parity in equations:
        if keep is not None:
            outside=mask&~keep
            while outside:
                bit=outside.bit_length()-1
                if bit not in outer:
                    outer[bit]=mask,parity
                    break
                d,b=outer[bit]
                mask,parity=mask^d,parity^b
                outside=mask&~keep
            if outside:
                continue
        while mask:
            bit=mask.bit_length()-1
            if bit not in inside:
                inside[bit]=mask,parity
                break
            d,b=inside[bit]
            mask,parity=mask^d,parity^b
        if not mask and parity:
            raise ValueError("the local affine equations are contradictory")
    for bit in sorted(inside):
        # Pivot rows only depend on lower sites. Eliminate this pivot from the later rows.
        mask,parity=inside[bit]
        for later in inside:
            if later>bit and inside[later][0]&(1<<bit):
                a,b=inside[later]
                inside[later]=a^mask,b^parity
    return tuple(inside[b] for b in sorted(inside))


def affine_sample(sites, equations, rng):
    value=rng.getrandbits(max(1,sites.bit_length())) & sites
    for mask,b in row_basis(equations):
        pivot=1<<(mask.bit_length()-1)
        if (mask&value).bit_count()%2 != b:
            value ^= pivot
    return value


def short_relations(checks, sites, cap):
    """Search connected checks meeting the requested sites. Fully sufficient at cap 3 times width under growth."""
    incident=defaultdict(set)
    for i,(mask,_) in enumerate(checks):
        x=mask
        while x:
            bit=x&-x
            incident[bit].add(i)
            x^=bit
    neighbors=[set() for _ in checks]
    for group in incident.values():
        for i in group:
            neighbors[i].update(group)
    roots={i for bit,group in incident.items() if bit&sites for i in group}
    todo=[(frozenset((i,)),*checks[i]) for i in roots] if cap else []
    seen={s for s,_,_ in todo}
    found=[]
    while todo:
        chosen,boundary,parity=todo.pop()
        if not boundary&~sites:
            found.append((boundary,parity))
        if len(chosen)>=cap:
            continue
        for i in set().union(*(neighbors[j] for j in chosen))-chosen:
            new=chosen|{i}
            if new not in seen:
                seen.add(new)
                d,b=checks[i]
                todo.append((new,boundary^d,parity^b))
    return row_basis(found)
