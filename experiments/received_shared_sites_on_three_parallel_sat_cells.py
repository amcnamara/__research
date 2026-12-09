"""Recover overlapping first rosters from signed numbered pivot stars and return one consistent word."""

from collections import defaultdict
from dataclasses import replace
from fractions import Fraction
from functools import partial
from itertools import repeat
from math import comb, lcm

from native_words_at_the_last_sat_temperature_after_a_private_message import LastCellNativeWords
from shared_first_sites_on_three_parallel_sat_cells import conditional_shells, solve_packing
from two_fixed_quantum_programs_on_named_sat_site_neighborhoods import BufferedSitePrograms
from uniform_parity_prices_on_planted_parallel_sat_stars import _price_pair, parity


def mask(sites):
    return sum(1 << i for i in sites)


def orient(banks, first):
    result = []
    for bank in banks:
        for i, a, j, b in bank:
            if i not in first:
                i, a, j, b = j, b, i, a
            if i not in first or j in first:
                raise ValueError("each ternary must have one site on the inferred first shore")
            result.append((i,a,j,b))
    return tuple(result)


def recovered_cell_sections(native, addresses, incoming, expected_cells=None):
    addresses = tuple(addresses)
    count, extra = divmod(len(native.rows),11)
    if (not count or extra or (expected_cells is not None and count != expected_cells)
            or set(addresses) != set(range(len(native.rows)))):
        raise ValueError("the receiver requires all eleven retained pivots of each cell")
    records = native.restriction(addresses)
    pins = BufferedSitePrograms(records, len(native.sites), 1).pinned
    pos = {v: i for i,v in enumerate(native.sites)}
    groups = defaultdict(lambda: [[], []])
    for pivot, a, b in native.checks.model.rows:
        groups[abs(pivot)][pivot < 0].append((pos[abs(a)], int(a > 0), pos[abs(b)], int(b > 0)))
    free, unary = defaultdict(list), defaultdict(list)
    fixed_count = fixed_loss = 0
    for pivot in native.checks.pivots:
        banks = groups[pivot]
        sites = frozenset(k for bank in banks for i,_,j,_ in bank for k in (i,j))
        if len(sites) != 60 or any(len(bank) != 15 for bank in banks):
            raise ValueError("a matched star needs sixty distinct sites and two full banks")
        active = frozenset(i for i in sites if not (pins >> i & 1))
        if not active:
            fixed_count += 1
            fixed_loss += min(sum((incoming >> i & 1) == a and (incoming >> j & 1) == b
                                  for i,a,j,b in bank) for bank in banks)
        elif len(active) == 30:
            unary[active].append(((0,2),orient(banks, active)))
        elif active == sites:
            free[active].append(banks)
        else:
            raise ValueError("unrecognized boundary of a received star")
    if fixed_count != 3*count or fixed_loss or len(free) != count or any(len(banks) != 4 for banks in free.values()):
        raise ValueError("expected four free stars and three zero-cost pinned pivots per cell")
    groups = []
    for scope, four in sorted(free.items(), key=lambda x: sorted(x[0])):
        matches = [x for x in unary if x <= scope]
        if len(matches) != 1:
            raise ValueError("the unary contacts must identify a unique first roster in each packet")
        first = matches[0]
        second = scope - first
        if len(unary[first]) < 4:
            raise ValueError("each packet needs four unary contacts")
        local, unary[first] = unary[first][:4], unary[first][4:]
        pair = [((0,1), orient(banks, first)) for banks in four]
        cell = _price_pair(pair+local, 0, 1, {0:mask(first),1:mask(second)}, incoming)
        groups.append((first,second,cell))
    if any(unary.values()):
        raise ValueError("some unary charges were unassigned")
    all_first = set.union(*(set(s[0]) for s in groups))
    all_second = set.union(*(set(s[1]) for s in groups))
    if all_first & all_second or len(all_second) != 30*count:
        raise ValueError("partner groups must be private and disjoint from every first group")
    common = frozenset.intersection(*(s[0] for s in groups))
    if sum(len(s[0]-common) for s in groups) != len(all_first-common):
        raise ValueError("the layout has a pair-only first-site overlap")
    aligned = []
    shared_order = None
    for _, _, cell in groups:
        order = tuple(frozenset(i for i,_,_ in bank) & common
                      for bank in (cell.bijection[:15],cell.bijection[15:]))
        if shared_order is None:
            shared_order = order
        elif order != shared_order:
            if order[::-1] != shared_order:
                raise ValueError("the banks split the common sites differently")
            cell = replace(cell, bijection=cell.bijection[15:]+cell.bijection[:15])
        aligned.append(cell)
    wanted = tuple(parity((c.section ^ incoming) & mask(first)) for (first,_,_),c in zip(groups,aligned,strict=True))
    return pins,tuple(aligned),tuple(tuple(sorted(s)) for s in shared_order),wanted


def parse_cells(native, addresses, incoming, expected_cells=3):
    pins,cells,common,wanted = recovered_cell_sections(native,addresses,incoming,expected_cells)
    shared = mask(common[0]+common[1])
    if len(set(wanted)) != 1 or len({c.section & shared for c in cells}) != 1:
        raise ValueError("a common signed frame and the same vulnerable parity are required")
    return pins,cells,common,wanted[0]


def weighted_choice(table, rng):
    denominator = lcm(*(Fraction(v).denominator for v in table.values()))
    total = int(sum(table.values()) * denominator)
    rank = rng.randrange(total)
    for key, v in table.items():
        w = int(v*denominator)
        if rank < w:
            return key
        rank -= w
    raise ArithmeticError("rank lies outside the probability table")


def complete_shell_law(counts,size,packed):
    value, _, used = packed
    law = defaultdict(Fraction, used)
    every = [Fraction() for _ in counts]
    for pattern, weight in used.items():
        for z in pattern:
            every[z] += weight/size
    for z, count in enumerate(counts):
        if count != every[z]:
            law[(z,)*size] += count-every[z]
    if (min(law.values()) < 0 or sum(law.values()) != sum(counts)
            or sum(v for t,v in law.items() if 16*sum(t) < 99*size) != value):
        raise ArithmeticError("the completed shell coupling does not realize its price")
    return law


class SharedSiteWords:
    def __init__(self, printed, addresses, physical, *, packing=None, expected_cells=3):
        self.native = LastCellNativeWords(printed)
        self.incoming = sum((1 ^ physical[abs(self.native.mapping[v])] ^ int(self.native.mapping[v] < 0)) << i
                            for i,v in enumerate(self.native.sites))
        self.pins, self.cells, self.common, self.p = parse_cells(self.native, addresses, self.incoming, expected_cells)
        self.h = tuple(map(len, self.common))
        if packing is None and len(self.cells) != 3:
            from finite_packing_of_shared_bank_sat_words import finite_packing
            packing = partial(finite_packing,cells=len(self.cells))
        self.packing = solve_packing if packing is None else packing

    def signed_word(self):
        shared = mask(self.common[0] + self.common[1])
        out = self.incoming & self.pins
        for cell in self.cells:
            first = mask(i for i, _, _ in cell.bijection)
            second = mask(j for _, j, _ in cell.bijection)
            section = cell.section
            if parity((self.incoming ^ section) & first):
                editable = shared or first
                section ^= editable & -editable
            out |= section | (self.incoming & second)
        return self.native.complete(out)

    def conditional_law(self, a, b):
        counts = conditional_shells(*self.h, a, b, self.p)
        if not any(counts):
            raise ValueError("the shared counts violate the actual parity")
        return complete_shell_law(counts,len(self.cells),self.packing(counts))

    def fill(self, shared, triple, rng, *, private_rngs=None):
        counts = [(shared & mask(s)).bit_count() for s in self.common]
        support = set(self.common[0]) | set(self.common[1])
        if shared & ~mask(support):
            raise ValueError("shared bits must refer to received common sites")
        out = self.incoming & self.pins
        sources = repeat(rng,len(self.cells)) if private_rngs is None else private_rngs
        for cell, z, local_rng in zip(self.cells, triple, sources, strict=True):
            banks = [[i for i,_,_ in bank if i not in support]
                     for bank in (cell.bijection[:15],cell.bijection[15:])]
            choices = {(i,j): comb(len(banks[0]),i)*comb(len(banks[1]),j)
                       for i in range(len(banks[0])+1) for j in range(len(banks[1])+1)
                       if min(counts[0]+i,counts[1]+j) == z and (sum(counts)+i+j) % 2 == self.p}
            if not choices:
                raise ValueError("a requested shell has no private word over the shared sites")
            n0,n1 = weighted_choice(choices, local_rng)
            vulnerable = shared | mask(local_rng.sample(banks[0],n0)) | mask(local_rng.sample(banks[1],n1))
            left = cell.section ^ vulnerable
            right = sum(((left >> i & 1) ^ flip) << j for i,j,flip in cell.bijection)
            out |= left | right
        loss, word = self.native.complete(out)
        if loss != 5*sum(triple):
            raise ArithmeticError("literal completion violates the shared-word price")
        return loss, word

    def draw_shared(self, rng):
        sites = self.common[0]+self.common[1]
        bits = rng.getrandbits(len(sites))
        if len(sites) == 30 and parity(bits) != self.p:
            bits ^= 1
        return mask(site for i,site in enumerate(sites) if bits >> i & 1)

    def draw(self, rng):
        shared = self.draw_shared(rng)
        a,b = [(shared & mask(s)).bit_count() for s in self.common]
        triple = list(weighted_choice(self.conditional_law(a,b),rng))
        rng.shuffle(triple)
        return self.fill(shared,triple,rng)
