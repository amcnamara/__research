"""Repair original planar SAT exteriors while keeping the observed pins, parities and measured XORs."""

from dataclasses import dataclass

from canceling_unobserved_star_components_in_activity_polynomials import indices
from named_parities_on_observed_planar_sat_fibers import NamedParityFiber, impose
from pricing_observed_planar_sat_frames_at_the_native_verifier import ObservedFramePrices
from random_column_bases_on_affine_sat import columns_of
from synthesizing_pauli_clause_updates import parity


@dataclass
class NamedRepair:
    word: int
    aligned: int
    rank: int
    flipped: tuple
    odd: int
    certificate: tuple


class MeasuredNativeRepair:
    def __init__(self, reader, physical_pins, observations):
        self.reader = reader
        self.reference = reader.condition(reader.read_pins(physical_pins))
        self.fiber = NamedParityFiber(reader.native, self.reference, observations)
        self.prices = ObservedFramePrices.received(reader)
        self.columns = columns_of(self.fiber.checks, self.reference.sites)
        self.rhs = sum(value << i for i, (_,value) in enumerate(self.fiber.checks))
        self.special = {}
        self.pure = self.reference.fixed_word
        self.directions = []
        self.where = {}
        basis = {}
        for key in sorted(self.reference.pivots):
            group = tuple(indices(self.reference.bundles[key]))
            mixed = [v for v in group if len(self.prices.literal_signs[v]) > 1]
            if len(mixed) > 1:
                raise ValueError("more than one sign-changing lane in a free bundle")
            comp = mixed[0] if mixed else group[0]
            self.special[key] = comp
            for site in group:
                if site == comp:
                    continue
                (sign,) = self.prices.literal_signs[site]
                self.pure |= sign << site
                self.where[site] = key
                column = self.columns[site] ^ self.columns[comp]
                combination = 1 << len(self.directions)
                self.directions.append(site)
                while column:
                    p = column.bit_length()-1
                    if p not in basis:
                        basis[p] = column, combination
                        break
                    c, mask = basis[p]
                    column, combination = column ^ c, combination ^ mask
        self.basis = basis
        self.rank = len(basis)
        if self.rank != len(self.fiber.lanes):
            raise ArithmeticError("the parity-preserving physical rank changed with the compensating lane")

    def complementary_inventory(self):
        """Check the signed extra quarter-R bound on the actual distinguished name of each star."""
        repeats = self.reference.repeats
        signs = {v: [dict(), dict()] for v in self.special}
        for kind, groups, ends, weight in self.prices.tables:
            if kind < 2:
                for group, end in zip(groups, ends, strict=True):
                    if group in self.special:
                        mark = self.special[group]
                        sign = next(s for v,s in end if v == mark)
                        counts = signs[group][kind]
                        counts[sign] = counts.get(sign,0) + weight
        return all(len(free) == len(mixed) == 1 and set(free).isdisjoint(mixed) and
                   sum(free.values()) == 3*repeats and sum(mixed.values()) == 2*repeats
                   for free,mixed in signs.values())

    def repair(self, named=None):
        ref = self.reference
        if named is None:
            spins = impose(0, self.fiber.logical)
            parities = {group: ((spins>>i)&1)^ref.gauge[group] for i,group in enumerate(ref.nodes)}
        else:
            if named < 0 or named.bit_length()>ref.sites or named & ref.pinned != ref.fixed_word:
                raise ValueError("the source word disagrees with the observed pins")
            parities = {group: parity(named & ref.bundles[group]) for group in self.special}
        aligned = self.pure
        for group, comp in self.special.items():
            if parity(aligned & ref.bundles[group]) != parities[group]:
                aligned ^= 1 << comp
        defect = self.rhs ^ sum(parity(aligned & row) << i for i,(row,_) in enumerate(self.fiber.checks))
        missing = 0
        while defect:
            top = defect.bit_length()-1
            if top not in self.basis:
                raise ValueError("measured XORs exclude the supplied bundle-parity vector")
            c, which = self.basis[top]
            defect, missing = defect ^ c, missing ^ which
        flips = tuple(self.directions[i] for i in indices(missing))
        word = aligned
        counts = dict.fromkeys(self.special,0)
        for v in flips:
            group = self.where[v]
            counts[group] += 1
            word ^= (1<<v) ^ (1<<self.special[group])
        if any(parity(word & row) != value for row,value in self.fiber.checks):
            raise ArithmeticError("incorrect measured physical completion")
        # Charge each observed star with its actual two banks and its own multiplicity.
        bound = [0,0,0]
        for kind, groups, ends, weight in self.prices.tables:
            if kind == 2:
                both = [int(((word>>a)&1)!=s and ((word>>b)&1)!=t)
                        for (a,s),(b,t) in zip(*ends,strict=True)]
                cost = min(sum(both[:15]),sum(both[15:]))
            else:
                budgets = []
                for group,end in zip(groups,ends,strict=True):
                    if group in counts:
                        special = self.special[group]
                        sign = next(s for site,s in end if site == special)
                        charged = counts[group] + int(((word>>special)&1)!=sign)
                        budgets.append(charged//2)
                cost = min(budgets)
            bound[kind] += weight*cost
        return NamedRepair(word,aligned,self.rank,flips,sum(t%2 for t in counts.values()),tuple(bound))
