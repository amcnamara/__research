"""Exact finite-coordinate price of a sampled local majority after a common Gram draw."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product

from independent_repairs_of_mixed_clause_grams import apply_independent
from gaussian_witnesses_on_signed_ordinary_triples import loss


def local_readouts(names, reference, vectors, atoms, prefix):
    """Return the joint relative bits and their integer counts after a coordinate prefix."""
    names = tuple(sorted(names))
    directions = [vectors[v] for v in (*names,reference)]
    n = len(directions[0])
    initial = tuple(sum(z*a for z,a in zip(prefix,vector)) for vector in directions)
    table = {initial:1}
    weights = Counter(atoms)
    for j in range(len(prefix),n):
        column = tuple(v[j] for v in directions)
        new = Counter()
        for partial,count in table.items():
            for z,frequency in weights.items():
                new[tuple(v+z*a for v,a in zip(partial,column))] += count*frequency
        table = new
    histogram = Counter()
    for values,count in table.items():
        reference_bit = values[-1]<0
        histogram[tuple(int((v<0)^reference_bit) for v in values[:-1])] += count
    return [(dict(zip(names,bits)),count) for bits,count in histogram.items()]


def sampled_price(rows, pivots, vectors, reference, atoms, sample_size, prefix=()):
    """Average the actual score of the sampled-majority choice over all row samples."""
    if sample_size<1 or not atoms:
        raise ValueError("a positive sample size and nonempty coordinate law are required")
    n = len(vectors[reference])
    if len(prefix)>n or any(z not in atoms for z in prefix):
        raise ValueError("the prefix must lie in the coordinate law")
    degrees = defaultdict(list)
    plain = []
    pivots = set(pivots)
    for row in rows:
        eligible = [lit for lit in row if abs(lit) in pivots]
        if len(eligible)>1:
            raise ValueError("two pivots share an ordinary row")
        if not eligible:
            plain.append(row)
            continue
        root = eligible[0]
        degrees[abs(root)].append((int(root>0), tuple(v for v in row if v!=root)))
    memo = {}
    def laws(neighbors):
        key = tuple(sorted({abs(v) for pair in neighbors for v in pair}))
        if key not in memo:
            memo[key] = local_readouts(key,reference,vectors,atoms,prefix)
        return memo[key]
    def critical(pair,bits):
        return all(bits[abs(v)]==(v<0) for v in pair)
    total = sum(count for row in plain for bits,count in laws([row]) if critical(row,bits))
    for entries in degrees.values():
        errors = 0
        for sample in product(entries,repeat=sample_size):
            for wanted,neighbors in entries:
                for bits,count in laws([pair for _,pair in sample]+[neighbors]):
                    if not critical(neighbors,bits):
                        continue
                    balance = sum(2*value-1 for value,pair in sample if critical(pair,bits))
                    errors += count * (int(balance>=0)!=wanted)
        total += Fraction(errors,len(entries)**sample_size)
    return Fraction(total,len(atoms)**(n-len(prefix)))


def derandomize(rows,pivots,vectors,reference,atoms,sample_size):
    """Return an exact independent repair with score at most its initial sampled price."""
    initial = sampled_price(rows,pivots,vectors,reference,atoms,sample_size)
    prefix = ()
    previous = initial
    for _ in vectors[reference]:
        value,z = min((sampled_price(rows,pivots,vectors,reference,atoms,sample_size,prefix+(z,)),z)
                      for z in set(atoms))
        if value>previous:
            raise ArithmeticError("no nonincreasing normal-coordinate continuation")
        prefix += (z,)
        previous = value
    homogeneous = {v:int(sum(a*z for a,z in zip(row,prefix))<0) for v,row in vectors.items()}
    raw = {v:bit^homogeneous[reference] for v,bit in homogeneous.items() if v!=reference}
    after,_ = apply_independent(rows,raw,pivots)
    if loss(rows,after)>previous:
        raise ArithmeticError("full majority repair exceeded its sampled score")
    return after,initial
