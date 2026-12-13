"""Enumerate Boolean words through compressed evaluation spaces.

On the covered systems a constant degree allowance suffices. Each round uses
only last round's basis multiplied by at most allowance+2 variables. A budget
limits the permanent basis rather than the number of intermediate columns.
"""

from collections import defaultdict
from itertools import combinations

from closed_public_products_below_the_last_degree import (
    evaluate, indexbits, insert, normal)
from local_prime_equations_for_a_first_public_prism_pair import pins
from pinning_maximal_classes_of_affinely_hidden_binary_clauses import (
    acquire, kernel, saturated, units)
from surviving_public_selector_monomials import leaves, order


def terms(n,d):
    return [sum(x) for i in range(min(d,n)+1) for x in combinations(units(n),i)]


def extend(n,low,W,rules,d,allowance):
    """W represents degrees through d-1. Project a degree d+allowance test."""
    extra = allowance+1
    small = [terms(n,i) for i in range(extra+2)]
    targets = {x|v for x in W for v in small[1]}
    cells = {x|v for x in W for v in small[extra]}
    cells.update(x|v for x in W if x.bit_count()<d-1 for v in small[extra+1])
    names = sorted(targets,key=order)+sorted(cells-targets,key=order)
    pos = {x:i for i,x in enumerate(names)}
    span = {}

    def put(f,shift):
        row = 0
        for v in f:
            row ^= 1<<pos[v|shift]
        insert(span,row)

    for f in low:
        deg = max(x.bit_count() for x in f)
        for shift in {w|u for w in W for u in small[extra-deg]}:
            put(f,shift)
    for f in rules:
        for shift in small[extra]:
            put(f,shift)

    # Eliminate the extra products first. Only target columns can survive
    # in the reduction of another target.
    B = [x for x in names[:len(targets)] if pos[x] not in span]
    red = {x:{names[j] for j in indexbits(normal(span,1<<pos[x]))}
           for x in targets}
    return B,red,len(names)


def solve(n,rows,cap,allowance=2):
    """Return all primary words, or None for a cap or consistency refusal."""
    if n<0 or cap<1 or allowance<1:
        raise ValueError("nonnegative dimension and positive bounds required")
    F = tuple(map(frozenset,rows))
    if any(x<0 or x.bit_length()>n or x.bit_count()>2 for f in F for x in f):
        raise ValueError("expected Boolean quadratics")
    low = saturated(n,F)
    log = []
    W = [0]
    rules = []
    for d in range(1,n+2):
        B,red,size = extend(n,low,W,rules,d,allowance)
        log.append((d,len(B),size))
        if not B:
            return [],log
        if len(B)>cap or B[:len(W)]!=W:
            return None,log
        if B==W:
            pos = {x:i for i,x in enumerate(B)}
            cols = [[sum(1<<pos[y] for y in red[x|i]) for x in B] for i in units(n)]
            words = leaves(cols,{})
            return [z for z in words if not any(evaluate(f,z) for f in F)],log
        rules = [red[x]^{x} for x in red if red[x]!={x}]
        W = B
    return None,log


def wire_directions(clauses):
    """Independent homogeneous XOR changes for a fixed primary word.

    Called only after the signed-gate reader accepts. Frozen names and all
    names in a non-parity constraint are held fixed.
    """
    fixed = pins(clauses)
    names = {abs(i) for row in clauses for i in row}-fixed.keys()
    groups = defaultdict(set)
    for row in clauses:
        if any(fixed.get(abs(i))==int(i>0) for i in row):
            continue
        rest = frozenset(i for i in row if abs(i) not in fixed)
        groups[frozenset(map(abs,rest))].add(rest)
    for scope,group in groups.items():
        if len(group)!=4:
            names.difference_update(scope)
    wire = sorted(names)
    at = {x:1<<i for i,x in enumerate(wire)}
    rows = [sum(at.get(i,0) for i in scope) for scope,g in groups.items() if len(g)==4]
    return [{wire[i] for i in indexbits(x)} for x in kernel(len(wire),rows)]


def read(clauses,cap,allowance=2):
    """All signed assignments, including any free XOR wires, or a refusal."""
    if cap<1:
        raise ValueError("positive assignment cap required")
    clauses = tuple(clauses)
    data = acquire(clauses)
    if data is None:
        return None,[]
    n,F,expand,_,free = data
    words,log = solve(n,F,max(1,cap>>free),allowance)
    if words is None or len(words)<<free>cap:
        return None,log
    if not words:
        return [],log
    changes = wire_directions(clauses) if free else []
    if len(changes)!=free:
        raise ArithmeticError("wrong auxiliary dimension")
    result = []
    for z in words:
        base = expand(z)
        for selection in range(1<<free):
            word = dict(base)
            for j in indexbits(selection):
                for i in changes[j]:
                    word[i] ^= 1
            if not all(any(word[abs(i)]==int(i>0) for i in row) for row in clauses):
                raise ArithmeticError("failed original signed clauses")
            result.append(word)
    return result,log


def small():
    from receiving_every_projected_mask_on_the_signed_clauses import (
        encode, linear_chart, marked, products)
    from separating_a_public_filter_by_cubic_pfaffian_consequences import five, printed
    from testing_public_signed_triples_without_a_complete_border import prohibited
    for n,F,seed,count in [(8,products(),0,61),(10,marked(4,2),5,19)]:
        clauses,_ = encode(n,linear_chart(n,F,seed),0,seed,preserve=True)
        answers,log = read(clauses,count)
        assert len(answers)==count==len({tuple(sorted(w.items())) for w in answers})
        assert read(clauses,count-1)[0] is None
        print("clauses, count, (degree, rank, workspace)",len(clauses),count,log)
    clauses = printed(5,five(),0)
    hi = max(abs(i) for row in clauses for i in row)
    clauses.extend(prohibited([hi+1,hi+2,hi+3],lambda bits:sum(bits)%2))
    words,log = read(clauses,36)
    assert len(words)==36==len({tuple(sorted(w.items())) for w in words})
    assert read(clauses,35)[0] is None
    print("extra wires",len(words),log)
    assert read(printed(5,five(True),0),1)[0]==[]


if __name__=="__main__":
    small()
