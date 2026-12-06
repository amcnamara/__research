"""Sum individual atoms after averaging the original buffered frame and retaining its hot label."""

from collections import defaultdict
from fractions import Fraction

from amplifying_a_reversible_program_on_buffered_named_sat_fibers import DyadicFilter
from synthesizing_pauli_clause_updates import parity
from two_fixed_quantum_programs_on_named_sat_site_neighborhoods import BufferedSitePrograms


def check():
    groups = (3,12,48,192)
    records = [(15,0),(15,0),(15,1),(60,0),(60,1),(240,1)]
    fiber = BufferedSitePrograms(records,8,1)
    assert fiber.pinned==15 and fiber.centers==1
    checks = 0
    for weight in (Fraction(1,4),Fraction(3,4)):
        for hot in (Fraction(0),Fraction(3,7),Fraction(1)):
            for cap in (None,0):
                atoms = defaultdict(Fraction)
                for frame in range(16):
                    s = fiber.imbalance(frame)
                    filt = DyadicFilter.for_frame(weight,s)
                    tags = [(1<<filt.tag_bits) if bit==filt.favored else filt.threshold for bit in (0,1)]
                    one = hot*tags[1]/((1-hot)*tags[0]+hot*tags[1])
                    if cap is not None and abs(s)>cap:
                        one = (hot+int(s>0))/2
                    masses = {frame|(u<<4):weight**sum(parity(mask&(frame|(u<<4)))^rhs for mask,rhs in records)
                              for u in range(16)}
                    partition = sum(masses.values())
                    for y,mass in masses.items():
                        for bit,q in enumerate((1-one,one)):
                            atoms[y^(fiber.centers if bit else 0),bit] += q*mass/(16*partition)
                assert sum(atoms.values())==1
                by_spin = defaultdict(list)
                for (x,bit),mass in atoms.items():
                    by_spin[tuple(parity(mask&x) for mask in groups),bit].append(mass)
                assert all(len(row)==16 and len(set(row))==1 for row in by_spin.values())
                checks += len(atoms)
    print("exact joint full-word and retained hot-label atom checks",checks)


if __name__=='__main__':
    check()
