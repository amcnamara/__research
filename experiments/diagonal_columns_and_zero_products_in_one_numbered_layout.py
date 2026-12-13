"""Use only the affine diagonal map, the marker and unconditional product zeros."""
from collections import defaultdict
from itertools import chain, combinations, product

from global_moment_test_for_a_prescribed_cubic_syndrome import extend_binary
from read_one_integer_from_numbered_syndrome_rows import layouts
from shared_integer_from_numbered_cubic_tables import trial
from shuffled_diagonal_supports_of_shared_demands import candidates


def extract(tensor):
    length = 1+max(map(max,tensor))
    forms = [tensor[i,i,i] for i in range(length)]
    zeros = [(i,j) for i,j in combinations(range(length),2)
             if tensor[i,i,j]==0 or tensor[i,j,j]==0]
    return forms,zeros


def tests(forms,zeros,marker,value):
    """Bit zero of a form is the constant coefficient. No tensor access."""
    zero_if_positive = defaultdict(set)
    for i,j in zeros:
        zero_if_positive[forms[i]].add(forms[j])
        zero_if_positive[forms[j]].add(forms[i])
    def constraints(i,bit):
        yield forms[i]^bit
        yield from zero_if_positive.get(forms[i]^(bit^1),())

    basis = {}
    if not extend_binary(basis,(marker^value,)):
        return None
    fixed = {}
    while True:
        inferred = {}
        tables = {}
        for r in (1,2,3):
            for s in combinations(range(len(forms)),r):
                good = [bits for bits in product((0,1),repeat=r)
                        if extend_binary(basis.copy(),chain.from_iterable(
                            constraints(i,b) for i,b in zip(s,bits)))]
                if not good:
                    return None
                for i,col in zip(s,zip(*good)):
                    if len(set(col))==1 and inferred.setdefault(i,col[0])!=col[0]:
                        return None
                tables[s] = good
        if fixed==inferred:
            return tables
        if not extend_binary(basis,chain.from_iterable(
                constraints(i,b) for i,b in inferred.items())):
            return None
        fixed = inferred


def read_projection(forms,zeros,marker,stats):
    possible = []
    for bit in (0,1):
        tables = tests(forms,zeros,marker,bit)
        ids = candidates(tables)
        log = stats[bit] = {"supports":ids}
        if trial(tables,len(forms),log,candidates=ids):
            possible.append(bit)
    return possible[0] if len(possible)==1 else None


def read(m,s,p,t,stats):
    for key,(tensor,marker) in layouts(m,s,p,t):
        log = stats[key] = {}
        forms,zeros = extract(tensor)
        log["length"] = len(forms)
        log["zeros"] = len(zeros)
        result = read_projection(forms,zeros,marker,log)
        if result is not None:
            return result
    return None
