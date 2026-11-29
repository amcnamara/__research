"""Construct a single right character on all conditioned versions of one outer scope."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product


def local_word(scope,word):
    return sum(word[v]<<j for j,v in enumerate(scope))


def odd_representation(allowed,target):
    if target in allowed:
        return (target,)
    return next((triple for triple in combinations(sorted(allowed),3)
                 if triple[0]^triple[1]^triple[2]==target),None)


def rotate(v):
    return ((v<<1)&7)|(v>>2)


def three_failed_clauses():
    # Six simultaneous coordinate-rotation orbits and their single fixed point.
    seeds = ((1,1,5),(3,5,2),(3,6,3),(1,2,1),(1,4,3),(3,3,1))
    result = [(7,7,7)]
    for start in seeds:
        word = start
        for _ in range(3):
            result.append(word)
            word = tuple(map(rotate,word))
    return tuple(result)


class SharedRightCharacters:
    def __init__(self,clauses,preferred=None):
        forbidden = defaultdict(set)
        occurrences = Counter()
        for row in clauses:
            scope = tuple(sorted(map(abs,row)))
            if len(scope)!=3 or 0 in scope or len(set(scope))!=3:
                raise ValueError("use proper ternary clauses")
            signs = {abs(v):int(v<0) for v in row}
            forbidden[scope].add(local_word(scope,signs))
            occurrences.update(scope)
        if not occurrences or max(occurrences.values())>5:
            raise ValueError("the shared-scope patch uses occurrence at most five")
        self.word = dict.fromkeys(occurrences,0) if preferred is None else dict(preferred)
        if self.word.keys()!=occurrences.keys() or any(b not in (0,1) for b in self.word.values()):
            raise ValueError("supply one Boolean value per old name")
        self.allowed = {scope:set(range(8))-corners for scope,corners in forbidden.items()}
        self.patched = []
        for scope,allowed in self.allowed.items():
            old = local_word(scope,self.word)
            if odd_representation(allowed,old) is None:
                new = min(allowed,key=lambda v:((v^old).bit_count(),v))
                self.word.update((site,(new>>j)&1) for j,site in enumerate(scope))
                self.patched.append(scope)
        self.representations = {scope:odd_representation(allowed,local_word(scope,self.word))
                                for scope,allowed in self.allowed.items()}
        if any(v is None for v in self.representations.values()):
            raise ArithmeticError("the degree-five affine patch did not produce all local lifts")

    def right_labels(self,scopes):
        scopes = tuple(sorted(tuple(sorted(scope)) for scope in scopes))
        if len(set(v for scope in scopes for v in scope))!=3*len(scopes):
            raise ValueError("a retained right question has pairwise disjoint clause scopes")
        blocks = []
        eligible = []
        targets = [local_word(scope,self.word) for scope in scopes]
        for i,scope in enumerate(scopes):
            if len(self.allowed[scope])==7 and targets[i] not in self.allowed[scope]:
                eligible.append(i)
            else:
                blocks.append(((i,),tuple((v,) for v in self.representations[scope])))
        if len(eligible)%2 and len(eligible)>=3:
            indices,eligible = eligible[:3],eligible[3:]
            blocks.append((indices,tuple(tuple(v^targets[j] for j,v in zip(indices,point))
                                         for point in three_failed_clauses())))
        if len(eligible)%2:
            i = eligible.pop()
            blocks.append(((i,),tuple((v^targets[i],) for v in (1,2,3))))
        for i,j in zip(eligible[::2],eligible[1::2]):
            blocks.append(((i,j),tuple((v^targets[i],v^targets[j]) for v in range(1,8))))
        pieces = [tuple(sum(value<<(3*i) for i,value in zip(indices,point)) for point in points)
                  for indices,points in blocks]
        return tuple(sum(terms) for terms in product(*pieces))


def project(label,coordinates):
    return sum(((label>>(3*j+coordinate))&1)<<j for j,coordinate in enumerate(coordinates))


def folded_right_bit(labels,domain,mask):
    """Read the same canonical address across all domains sharing the given scope."""
    if mask & ~domain:
        raise ValueError("the true set must lie on the conditioned satisfying domain")
    other = domain^mask
    named = min(mask,other)
    return (sum((named>>v)&1 for v in labels)%2) ^ (mask!=named)


def inner_prices(labels,coordinates,target,noise):
    """Exact even-triple and all-false probabilities at one disjoint outer question."""
    counts = Counter(project(v,coordinates) for v in labels)
    if {v for v,n in counts.items() if n%2}!={target}:
        raise ValueError("the supplied character must project in parity to the left dictator")
    noise = Fraction(noise)
    if not 0<=noise<=Fraction(1,2):
        raise ValueError("the registered bit-flip probability lies between zero and one half")
    attenuated = Fraction(1)
    inactive_removed = Fraction(1)
    for v,mass in counts.items():
        factor = (1+(1-2*noise)**mass)/2
        attenuated *= factor
        if v != target:
            inactive_removed *= factor
    return (1-attenuated)/2,(1-inactive_removed)/8


def middle_level_pass_certificate(clauses,model,repetitions,noise_exponent=25):
    """A rational sufficient test using the quiet half of Håstad's dyadic schedule at c=1/35."""
    if type(repetitions) is not int or repetitions<1 or type(noise_exponent) is not int or noise_exponent<25:
        raise ValueError("supply positive outer repetition and the registered dyadic noise exponent")
    scopes = [tuple(sorted(map(abs,row))) for row in clauses]
    if not scopes:
        raise ValueError("the old source must contain a clause")
    simple = shared = 0
    for scope in scopes:
        if local_word(scope,model.word) not in model.allowed[scope]:
            if len(model.allowed[scope])==7:
                simple += 1
            else:
                shared += 1
    ln_two_lower = Fraction(69,100)
    generic = Fraction(2*repetitions*(simple+shared),len(scopes))/ln_two_lower
    paired = 1+Fraction(repetitions*(33*simple+40*shared),20*len(scopes))/ln_two_lower
    middle_exponent = noise_exponent+(71*noise_exponent+35)*(1<<(noise_exponent-1))
    return min(generic,paired)+2 <= middle_exponent


def bounded_incompatibility_seed(clauses):
    """Deterministically put at most 3/7 of the old clauses on incompatible signed scopes."""
    clauses = tuple(clauses)
    model = SharedRightCharacters(clauses)
    weights = Counter(tuple(sorted(map(abs,row))) for row in clauses)
    fixed = {}
    for scope,allowed in model.allowed.items():
        if len(allowed)<=4:
            choice = min(allowed)
            fixed.update((v,(choice>>i)&1) for i,v in enumerate(scope))
    light = [(scope,allowed,weights[scope]) for scope,allowed in model.allowed.items()
             if fixed.keys().isdisjoint(scope)]
    for v in sorted(model.word.keys()-fixed.keys()):
        costs = []
        for bit in (0,1):
            fixed[v] = bit
            cost = Fraction()
            for scope,allowed,weight in light:
                if v in scope:
                    possible = [x for x in range(8) if all(site not in fixed or fixed[site]==(x>>i)&1
                                                           for i,site in enumerate(scope))]
                    cost += Fraction(weight*sum(x not in allowed for x in possible),len(possible))
            costs.append(cost)
        fixed[v] = int(costs[1]<costs[0])
    return fixed
