"""Local table permissions, canonical lifted boxes, and negative-owner truncation."""

from itertools import combinations, product

from signed_span_programs_on_fixed_graph_permissions import PermissionClique


class TuplePermissions:
    """One input bit per named table entry, with consistency on shared variables."""

    def __init__(self, scopes, alphabet):
        self.scopes = tuple(tuple(s) for s in scopes)
        if alphabet < 1 or not self.scopes or any(len(set(s)) != len(s) for s in self.scopes):
            raise ValueError("invalid table system")
        self.alphabet = alphabet
        self.variables = tuple(sorted(set().union(*self.scopes)))
        self.entries = tuple((g,a) for g,s in enumerate(self.scopes)
                             for a in product(range(alphabet),repeat=len(s)))
        self.index = {entry:i for i,entry in enumerate(self.entries)}

    def assignments(self):
        for values in product(range(self.alphabet),repeat=len(self.variables)):
            yield dict(zip(self.variables,values))

    def singletons(self, assignment):
        return sum(1 << self.index[g,tuple(assignment[v] for v in s)]
                   for g,s in enumerate(self.scopes))

    def projection(self, host_size, ports):
        classes = [[tuple(zip(s,a)) for a in product(range(self.alphabet),repeat=len(s))]
                   for s in self.scopes]
        guarded = [(g,j) for g,c in enumerate(classes) for j in range(len(c))]

        def compatible(left,right):
            first = dict(left)
            return all(first.get(v,value) == value for v,value in right)

        return PermissionClique(host_size,classes,compatible,guarded,ports)

    def relabel(self, word, permutations):
        result = 0
        for i,(g,a) in enumerate(self.entries):
            if word >> i & 1:
                b = tuple(permutations[v][x] for v,x in zip(self.scopes[g],a))
                result |= 1 << self.index[g,b]
        return result

    def negative_lifted_table(self, right, forbidden):
        """Identity gadget with a zero row/column at the last alphabet element."""
        result = 0
        for i,(g,a) in enumerate(self.entries):
            reply = tuple(int(x == right[v] and x < self.alphabet-1)
                          for v,x in zip(self.scopes[g],a))
            if reply != tuple(forbidden[g]):
                result |= 1 << i
        return result


def owner_branch(program, owners):
    """Make the specified disabled rows free and erase the positive rows of their owners."""
    target, rows = program
    kept = []
    for label,vector in rows:
        if label is None:
            kept.append((None,vector))
        else:
            bit,positive = label
            if positive and bit not in owners:
                kept.append((label,vector))
            elif not positive and bit in owners:
                kept.append((None,vector))
    return target,kept


def span_disjunction(branches):
    """One free row per target implements their identification in independent blocks."""
    branches = list(branches)
    dimension = 1+sum(len(target) for target,_ in branches)
    start = 1
    rows = []
    for target,terms in branches:
        stop = start+len(target)
        for label,vector in terms:
            row = [0]*dimension
            row[start:stop] = vector
            rows.append((label,row))
        tie = [0]*dimension
        tie[0] = 1
        tie[start:stop] = [-v for v in target]
        rows.append((None,tie))
        start = stop
    return [1]+[0]*(dimension-1),rows


def truncated(program, budget):
    if budget < 0:
        raise ValueError("negative owner budget")
    bits = sorted({a[0] for a,_ in program[1] if a is not None and not a[1]})
    return span_disjunction(owner_branch(program,set(t))
                            for k in range(min(budget,len(bits))+1) for t in combinations(bits,k))


def path_program(terms):
    """A disjunction of nonempty conjunctions realized by separate source-target paths."""
    terms = tuple(tuple(t) for t in terms)
    if any(not term for term in terms):
        return [0],[]
    dim = 2+sum(len(term)-1 for term in terms)
    next_site = 2
    rows = []
    for term in terms:
        path = [0,*range(next_site,next_site+len(term)-1),1]
        next_site += len(term)-1
        for label,u,v in zip(term,path,path[1:]):
            row = [0]*dim
            row[u],row[v] = 1,-1
            rows.append((label,row))
    return [1,-1]+[0]*(dim-2),rows
