"""Recover simultaneous signed count coordinates, with or without token incidence.

The two row systems share physical singleton names, but can use arbitrary,
different row bases.  A coefficient-only alignment is a kernel statement.
Only a genuine partition (or distinct nonzero classes) licenses a physical
assignment.  The complete numbered reader uses real token incidence.
"""
from dataclasses import dataclass

from cluster_counts_before_a_common_signed_row import blocks


@dataclass(frozen=True)
class Alignment:
    groups: tuple                 # ((label, desired bit), ...) per common column
    checks: dict                  # rows on the shifted counts d+1
    constants: dict               # each equation is row . (d+1) + constant = 0
    certified_partition: bool     # on the stated printer promise, visible pools

    @property
    def centered(self):
        return not any(any(c) for c in self.constants.values())


def align(fields, ids=None, partition=None):
    """The fields are two affine systems in the singleton convention of Space.

    Without ids or a partition, only labels occurring in the fields are used.
    Without a partition, identical repeated classes can be split algebraically.
    Use a partition when absent or repeated checks need actual token fillings.
    """
    if ids is not None:
        ids = tuple(ids)
    support = set()
    for q in (3, 5):
        for row in fields[q]:
            for term, coeff in row.items():
                if term and coeff % q:
                    name, = term
                    support.add(name)
    unique = True
    if partition is None:
        names = sorted(support if ids is None else ids)
        if not support.issubset(names) or len(set(names)) != len(names):
            raise ValueError("bad site set")
        classes = blocks(fields, names)
        partition = []
        for group in classes:
            if len(group) % 133:
                raise ValueError("partial class")
            unique &= len(group) == 133 and group[0][0] in support
            partition.extend(group[j:j+133] for j in range(0, len(group), 133))
    groups = tuple(tuple(g) for g in partition)
    owner = {}
    for i, g in enumerate(groups):
        if len(g) != 133:
            raise ValueError("wrong pool size")
        for j, bit in g:
            if bit not in (0, 1) or j in owner:
                raise ValueError("bad signed partition")
            owner[j] = i, bit
    if not support.issubset(owner) or ids is not None and set(ids) != owner.keys():
        raise ValueError("unaccounted site")
    checks, constants = {}, {}
    for q in (3, 5):
        checks[q], constants[q] = [], []
        for row in fields[q]:
            c = row.get((), 0)
            coeff = [0] * len(groups)
            uses = [0] * len(groups)
            for term, a in row.items():
                if not term or not a % q:
                    continue
                idx, bit = owner[term[0]]
                c += (1-bit) * a
                x = (2*bit-1) * a % q
                if uses[idx] and x != coeff[idx]:
                    raise ValueError("wrong relative polarity")
                coeff[idx] = x
                uses[idx] += 1
            if not all(t in (0, 133) for t in uses):
                raise ValueError("partially active pool")
            checks[q].append(tuple(coeff))
            constants[q].append((c + 59 * sum(coeff)) % q)
    return Alignment(groups, checks, constants, bool(unique))
