"""Compress signed AND gates and parity rows before the public subspace search."""

from collections import defaultdict

from closed_public_products_below_the_last_degree import evaluate, search
from local_prime_equations_for_a_first_public_prism_pair import pins
from surviving_public_selector_monomials import product_term


def acquire(rows):
    fixed = pins(rows)
    if fixed is None:
        return None
    names = {abs(i) for row in rows for i in row} - fixed.keys()
    grouped = defaultdict(set)
    for row in rows:
        if not any(fixed.get(abs(i))==int(i>0) for i in row):
            grouped[frozenset(abs(i) for i in row if abs(i) not in fixed)].add(
                frozenset(i for i in row if abs(i) not in fixed))
    binrows = {next(iter(c)) for a,c in grouped.items() if len(a)==2 and len(c)==1}
    used = set()
    gates = {}
    linear = []
    for a,c in grouped.items():
        if len(a)==2 and len(c)==1:
            continue
        if len(a)!=3:
            return None
        if len(c)==4:
            signs = {sum(i<0 for i in row)%2 for row in c}
            if len(signs)!=1:
                return None
            linear.append((set(a),1-signs.pop()))
            continue
        if len(c)!=1:
            return None
        row, = c
        candidates = []
        for i in row:
            links = {frozenset((-i,-j)) for j in row if i!=j}
            if links<=binrows:
                candidates.append((i,links))
        if len(candidates)!=1:
            return None
        i,links = candidates[0]
        used.update(links)
        if abs(i) in gates:
            return None
        gates[abs(i)] = i<0,tuple(-j for j in row if i!=j)
    if used!=binrows:
        return None
    inputs = {abs(j) for _,legs in gates.values() for j in legs}
    if inputs.intersection(gates) or len(inputs)<2:
        return None
    aux = names-inputs-gates.keys()
    atoms = {v:{1<<i} for i,v in enumerate(sorted(inputs))}
    for i,(flip,(a,b)) in gates.items():
        f = atoms[abs(a)]^({0} if a<0 else set())
        g = atoms[abs(b)]^({0} if b<0 else set())
        result = {0} if flip else set()
        for x in f:
            result ^= product_term(g,x)
        atoms[i]=result
    # Leave the nonlinear names in place until the auxiliary XOR wires
    # have been eliminated. All surviving equations are then quadratic.
    pivots = {}
    eqs = []
    for support,rhs in linear:
        while support&aux:
            j = max(support&aux)
            if j not in pivots:
                pivots[j] = support,rhs
                break
            y,r = pivots[j]
            support ^= y
            rhs ^= r
        else:
            eq = {0} if rhs else set()
            for i in support:
                eq ^= atoms[i]
            eqs.append(eq)

    def expand(candidate):
        word = {**fixed,**{i:evaluate(f,candidate) for i,f in atoms.items()}}
        for j in sorted(aux):
            support,b = pivots.get(j,({j},0))
            word[j] = (b+sum(word[i] for i in support if i!=j))%2
        return word

    return len(inputs),eqs,expand,len(gates),len(aux)-len(pivots)


def solve(rows):
    rows = tuple(rows)
    parsed = acquire(rows)
    if parsed is None:
        return [],{"outside":True}
    n,eqs,expand,gate_count,free = parsed
    accepted,report = search(n,2,eqs)
    answer = []
    for x in accepted:
        word = expand(x)
        if all(any(word[abs(i)]==int(i>0) for i in row) for row in rows):
            answer.append(word)
    report.update(inputs=n,eqs=len(eqs),gates=gate_count,free=free)
    return answer,report
