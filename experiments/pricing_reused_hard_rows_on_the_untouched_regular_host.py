"""Equality pricing, affine controls, and a literal fixed-slot positive-optimum host."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, islice, product
from math import comb

from interpolating_a_basis_of_the_original_pivot_parities import round_affine
from preparing_biased_sections_through_random_cluster_bonds import coefficients
from regular_path_scopes_for_adversarial_ternary_clauses import coupled_clauses, expander_rows
from signed_population_classes_on_robust_row_inputs import loss


def coherent_gain(rows):
    """A named logical word and its integer advantage in eight times the loss."""
    names = sorted({abs(v) for row in rows for v in row})
    weights = coefficients(rows)
    if not weights:
        return dict.fromkeys(names,0),0
    term = max(weights,key=lambda s:abs(weights[s]))
    index = {v:i for i,v in enumerate(names)}
    mask = sum(1 << index[v] for v in term)
    word,_ = round_affine(rows,names,[(mask,int(weights[term]>0))])
    gain = len(rows)-8*loss(rows,word)
    if gain<abs(weights[term]):
        raise ArithmeticError("the coherent word lost its Walsh advantage")
    return word,gain


def clone_price(rows,p,copies,degree):
    names = {abs(v) for row in rows for v in row}
    word,gain = coherent_gain(rows)
    hard_names = p*p*(1+copies*(len(names)-1))
    return word,copies*p**5*gain,degree*hard_names//3


def reuse_coset(rows,reused):
    """Mean, a named word, and the gain available from the best restricted Fourier term."""
    rows = tuple(tuple(r) for r in rows)
    names = sorted({abs(v) for r in rows for v in r})
    index = {v:i for i,v in enumerate(names)}
    masks = [sum(1 << index[abs(v)] for v in r) for r in rows]
    free = set(reused)
    if not free.issubset(range(len(rows))) or any(min(rows[i])<=0 for i in free):
        raise ValueError("expected addresses of retained positive rows")
    echelon = {}
    def reduce(s,sign):
        for b in sorted(echelon,reverse=True):
            if s >> b & 1:
                s ^= echelon[b][0]
                sign ^= echelon[b][1]
        return s,sign
    constraints = []
    for i in free:
        constraints.append((masks[i],1))
        s,t = reduce(masks[i],1)
        if s:
            echelon[s.bit_length()-1] = s,t
        elif t:
            raise ArithmeticError("positive rows have the all-one odd witness")
    spectrum = Counter()
    for row in rows:
        for size in range(4):
            for term in combinations(row,size):
                s = sum(1 << index[abs(v)] for v in term)
                representative,t = reduce(s,sum(v<0 for v in term)%2)
                spectrum[representative] += (-1)**t
    mean = F(spectrum.pop(0,0),8)
    spectrum = {s:v for s,v in spectrum.items() if v}
    gain = 0
    if spectrum:
        best = max(spectrum,key=lambda s:abs(spectrum[s]))
        gain = abs(spectrum[best])
        constraints.append((best,int(spectrum[best]>0)))
    word,_ = round_affine(rows,names,constraints)
    if loss(rows,word)>mean-F(gain,8):
        raise ArithmeticError("reported affine improvement did not score")
    return mean,gain,word


def one_even_block(rows,reused):
    """Minimize actual loss with one even matching block when the all-odd loss is flat."""
    rows = tuple(rows)
    mean,gain,word = reuse_coset(rows,reused)
    if gain:
        raise ValueError("the all-odd loss must be constant")
    blocks = [frozenset(rows[i]) for i in reused]
    owner = {v:i for i,block in enumerate(blocks) for v in block}
    if len(owner)!=3*len(blocks):
        raise ValueError("the retained rows must be a matching")
    polynomials = [Counter() for _ in blocks]
    for term,value in coefficients(rows).items():
        multiplicities = Counter(owner[v] for v in term if v in owner)
        for i,k in multiplicities.items():
            if k>=2:
                polynomials[i][frozenset(term)^blocks[i]] += value
    names = set(word)
    best = loss(rows,word)
    sparse_exteriors = True
    for i,(block,poly) in enumerate(zip(blocks,polynomials)):
        exterior = set().union(*(term for term,c in poly.items() if c))-block
        sparse_exteriors &= all(len(exterior & other)<=2 for other in blocks)
        sites = sorted(block)
        for bits in product(range(2),repeat=3):
            if sum(bits)%2:
                continue
            pinned = dict(zip(sites,bits))
            linear = Counter()
            for term,c in poly.items():
                outside = term-block
                if outside:
                    v, = outside
                    linear[v] += c*(-1)**sum(pinned[v] for v in term & block)
            trial = {v:int(linear[v]>0) for v in names}
            for j,other in enumerate(blocks):
                if j!=i and sum(trial[v] for v in other)%2==0:
                    v = min(other,key=lambda u:(abs(linear[u]),u))
                    trial[v] ^= 1
            trial.update(pinned)
            score = loss(rows,trial)
            if score<best:
                best,word = score,trial
    return mean,sparse_exteriors,word


class UntouchedHostControl:
    """One fixed registered Margulis path host, with an exact quarter of its slots retained."""
    def __init__(self):
        self.neighbors = tuple(tuple(row) for row in expander_rows(2,1,17))
        self.side = len(self.neighbors)
        self.degree = len(self.neighbors[0])
        self.old_count = self.side*self.degree**2
        self.quota = 3*self.old_count//4
        self.copies = 147
        neighborhood = self.neighbors[0]
        chosen = 1+neighborhood[0]
        base = 1+self.side
        c0,c1 = (1+2*self.side+i for i in neighborhood[:2])
        excluded = set(neighborhood)
        other = iter(1+i for i in range(self.side) if i not in excluded)
        reserved = {(0,0):chosen,(1,0):base,(2,0):c0,(2,1):c1}
        self.clouds = tuple(tuple(reserved[(v,j)] if (v,j) in reserved else next(other)
                                  for j in range(self.copies)) for v in range(6))
        self.rows = tuple(tuple(-x if abs(x)<=2 else x for x in row)
                          for row in coupled_clauses([[0]]))
        self.hard_sites = set().union(*self.clouds)
        self.internal = {tuple(sorted((chosen,base,c))) for c in (c0,c1)}
        self.hard_count = len(self.rows)*self.copies**3
        self.pad_count = self.quota-self.hard_count+len(self.internal)
        if not 0<=self.pad_count<=comb(self.side-1,3):
            raise ValueError("insufficient distinct positive filler padding")
        # Both internal rows share the first left port and were kept in the spanning set.
        d = self.degree
        tree_slots = [(i,j) for i in range(d) for j in range(d) if i==0 or j==0]
        extras = ((i,j) for i in range(1,d) for j in range(1,d))
        self.slots = tuple(tree_slots+[next(extras) for _ in range(d*d//4-len(tree_slots))])

    def host_row(self,center,i,j):
        ns = self.neighbors[center]
        return 1+ns[i],1+self.side+center,1+2*self.side+ns[j]

    def retained_rows(self):
        for mid in range(self.side):
            for a,b in self.slots:
                yield self.host_row(mid,a,b)

    def hard_row(self,index):
        if not 0<=index<self.hard_count:
            raise IndexError("hard address out of range")
        logical,tail = divmod(index,self.copies**3)
        a,tail = divmod(tail,self.copies**2)
        b,c = divmod(tail,self.copies)
        return tuple((1 if lit>0 else -1)*self.clouds[abs(lit)-1][j]
                     for lit,j in zip(self.rows[logical],(a,b,c)))

    def received(self):
        yield from self.retained_rows()
        for number,base_row in enumerate(self.rows):
            clouds = [self.clouds[abs(v)-1] if v>0 else tuple(-u for u in self.clouds[-v-1])
                      for v in base_row]
            if number:
                yield from product(*clouds)
            else:
                yield from (row for row in product(*clouds) if row not in self.internal)
        yield from islice(combinations(range(self.side+2,2*self.side+1),3),self.pad_count)
