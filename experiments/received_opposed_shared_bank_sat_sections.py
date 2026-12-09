"""Read each local signed section on one common physical fifteen-site SAT bank."""

from collections import Counter
from functools import cached_property
from math import comb
from random import Random

from native_words_at_the_last_sat_temperature_after_a_private_message import LastCellNativeWords
from received_shared_sites_on_three_parallel_sat_cells import mask, recovered_cell_sections, weighted_choice
from shared_first_sites_on_three_parallel_sat_cells import conditional_shells


class OpposedBankWords:
    def __init__(self,printed,addresses,physical):
        self.native = LastCellNativeWords(printed)
        self.incoming = sum((1 ^ physical[abs(self.native.mapping[v])] ^ int(self.native.mapping[v]<0)) << i
                            for i,v in enumerate(self.native.sites))
        self.pins,self.cells,common,self.parities = recovered_cell_sections(self.native,addresses,self.incoming)
        if sorted(map(len,common)) != [0,15]:
            raise ValueError("one full common bank and a private other bank are required")
        self.common = next(s for s in common if s)
        self.shared_mask = mask(self.common)
        self.reference = self.cells[0].section & self.shared_mask
        keys = [(sum((((c.section ^ self.reference) >> i)&1)<<j for j,i in enumerate(self.common)),p)
                for c,p in zip(self.cells,self.parities,strict=True)]
        self.types = tuple(sorted(set(keys)))
        self.members = tuple(tuple(i for i,k in enumerate(keys) if k==key) for key in self.types)
        self.sizes = tuple(map(len,self.members))

    @cached_property
    def common_counts(self):
        return Counter(tuple((s^delta).bit_count() for delta,_ in self.types) for s in range(1<<15))

    def counts(self,weight_vector):
        return tuple(conditional_shells(15,0,w,0,p) for w,(_,p) in zip(weight_vector,self.types,strict=True))

    @cached_property
    def private_sites(self):
        return tuple(tuple(i for i,_,_ in cell.bijection if not (self.shared_mask>>i&1)) for cell in self.cells)

    def write_private(self,shared,private_masks):
        if not 0 <= shared < 1<<15:
            raise ValueError("the reference pattern needs fifteen measured names")
        physical_common = self.reference ^ mask(i for j,i in enumerate(self.common) if shared>>j&1)
        out = self.incoming & self.pins
        price = 0
        for cell,p,sites,private in zip(self.cells,self.parities,self.private_sites,private_masks,strict=True):
            common_bad = (physical_common ^ cell.section)&self.shared_mask
            if private & ~mask(sites) or (private.bit_count()+common_bad.bit_count())%2!=p:
                raise ValueError("private sites or parity disagree with the received cell")
            left = cell.section ^ common_bad ^ private
            if left & self.shared_mask != physical_common:
                raise ArithmeticError("a local section changed the common physical bits")
            right = sum(((left>>i&1)^flip)<<k for i,k,flip in cell.bijection)
            out |= left|right
            price += 5*min(common_bad.bit_count(),private.bit_count())
        loss,word = self.native.complete(out)
        if loss != price:
            raise ArithmeticError("emitted signed sections do not attain their literal price")
        return loss,word

    def fill(self,shared,shells,rng):
        if len(shells)!=len(self.cells):
            raise ValueError("one shell per received cell is required")
        masks = [0]*len(self.cells)
        for (delta,p),members in zip(self.types,self.members,strict=True):
            a = (shared^delta).bit_count()
            for i in members:
                z = shells[i]
                choices = {j:comb(15,j) for j in range(16) if min(a,j)==z and (a+j)%2==p}
                if not choices:
                    raise ValueError("local parity and signed section exclude this shell")
                j = weighted_choice(choices,rng)
                masks[i] = mask(rng.sample(self.private_sites[i],j))
        return self.write_private(shared,masks)

    def direct_word(self):
        def best_at(count_vector):
            zs = [min(z for z,w in enumerate(row) if w) for row in self.counts(count_vector)]
            return sum(n*z for n,z in zip(self.sizes,zs,strict=True)),zs
        key = min(self.common_counts,key=lambda k:best_at(k)[0])
        shared = next(s for s in range(1<<15) if tuple((s^d).bit_count() for d,_ in self.types)==key)
        _,by_type = best_at(key)
        shells = [0]*len(self.cells)
        for members,z in zip(self.members,by_type,strict=True):
            for i in members:
                shells[i] = z
        return self.fill(shared,shells,Random(0))

    def independent_draw(self,rng):
        shared = rng.randrange(1<<15)
        shells = [0]*len(self.cells)
        for (delta,p),members in zip(self.types,self.members,strict=True):
            row = conditional_shells(15,0,(shared^delta).bit_count(),0,p)
            for i in members:
                shells[i] = weighted_choice(dict(enumerate(row)),rng)
        return self.fill(shared,shells,rng)
