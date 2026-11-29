"""Independently price every single defect, rounding, and the original two query records."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from random import Random

from alternating_cycle_distance_for_dense_gibbs_checks import matching_for_word
from check_certified_dual_distance_on_a_signed_matching_source import extend_xors, literal_score
from check_physical_gibbs_comparisons_on_signed_matching_sources import marked_family
from equality_of_recoded_physical_measurement_replies import recoded_predicates
from matching_alias_rank_for_dense_gibbs_measurements import component_options
from physical_gibbs_categories_in_the_endpoint_names import binary_endpoint_probes, fixed_category_cuts, read_endpoint_word
from physical_gibbs_comparisons_on_signed_matching_sources import (
    checksum, digit_intervals, guarded_three_contact_source)
from rounding_partly_active_guarded_matchings import GuardDecoder, flat_no_formula
from three_gibbs_levels_on_adjacent_sat_restrictions import ACCURACY


def mask(names):
    return sum(1 << (i-1) for i in names)


class OneDefectCounter:
    """Enumerate ring assignments and contract the actual logical packets conditional on old bits."""

    def __init__(self, d):
        self.d = d
        p = d.parent
        self.n, self.h = p.variables, p.variables+1
        groups = p.copies
        helper = set(p.helpers)
        self.blocks = []
        self.block_of = {}
        self.wire_of = {}
        self.domains = {v:(0,mask(group)) for v,group in enumerate(groups) if group}
        self.help_mask = mask(p.helpers)
        self.address = {v:(i,j) for i,group in enumerate(groups) for j,v in enumerate(group)}
        raw_index = {}
        old = d.repairs.old
        for j,packet in enumerate(old.packets):
            sites = tuple(v+1 for v,_ in packet)
            raw_index[tuple(sorted(sites))] = j
        for name, leaves in d.wires.items():
            group = groups[name]
            for t,(a,b,z) in enumerate(zip(group,group[1:]+group[:1],leaves,strict=True)):
                self.wire_of[raw_index[tuple(sorted((a,b,z)))]] = (name,t,a,b)
        logical = sorted((tuple(v+1 for v,_ in pack),j) for j,pack in enumerate(old.packets)
                         if not any(v+1 in helper for v,_ in pack))
        for j in range(self.n+len(p.original)):
            if j < self.n:
                rows = logical[j:j+1]
                private = (self.h+1+j,)
            else:
                start = self.n+5*(j-self.n)
                rows = logical[start:start+5]
                first = 2*self.n+2+7*(j-self.n)
                private = tuple(range(first,first+7))
            ext = sorted(v for row,_ in rows for v in row if self.address[v][0] <= self.h)
            tests = tuple((index,mask(row),mask(v+1 for v,b in old.packets[index] if b)) for row,index in rows)
            self.blocks.append((mask(ext),private,tests,tuple(ext)))
            for _,index in rows:
                self.block_of[index] = j
            for v in private:
                for t,z in enumerate(d.wires.get(v,())):
                    a,b = groups[v][t],groups[v][(t+1)%len(groups[v])]
                    self.block_of[raw_index[tuple(sorted((a,b,z)))]] = j
        self.baseline = [self.table(j,self.domains,None) for j in range(len(self.blocks))]
        self.labels = {}
        active_width = d.repairs.printed.source.variables
        for j,(packet,ports) in enumerate(zip(old.packets,d.repairs.logical,strict=True)):
            for (v,_),port in zip(packet,ports,strict=True):
                if port >= active_width:
                    self.labels[port-active_width] = (j,v+1)
        assert len(self.labels) == len(d.repairs.split.masters)

    def table(self, block, domains, bad):
        ext_mask,private,tests,ext = self.blocks[block]
        changed = [(scope,neg ^ ((1 << (bad[1]-1)) if bad is not None and j == bad[0] else 0))
                   for j,scope,neg in tests]
        result = {}
        private_words = [sum(opts) for opts in product(*(domains[i] for i in private))]
        for bits in product((0,1), repeat=len(ext)):
            outside = sum(b << (i-1) for b,i in zip(bits,ext,strict=True))
            counts = [0,0]
            for word in private_words:
                whole = word | outside
                if all(((whole ^ neg) & scope).bit_count() == 1 for scope,neg in changed):
                    counts[(word & self.help_mask).bit_count()%2] += 1
            result[outside & ext_mask] = counts
        return result

    def ring(self, name, t, changed):
        group = self.d.parent.copies[name]
        # Cut at the changed literal. Along the remaining ordered path there is at most one ascent.
        order = group[t+1:]+group[:t+1]
        options = []
        for zeros in range(len(order)+1):
            word = mask(order[zeros:])
            zword = 0
            for k,(a,b,z) in enumerate(zip(group,group[1:]+group[:1],self.d.wires[name],strict=True)):
                left = (word >> (a-1) & 1) ^ int(k==t and a==changed)
                right = (word >> (b-1) & 1) ^ int(k==t and b==changed)
                if left > right:
                    break
                zword |= (right-left) << (z-1)
            else:
                options.append(word | zword)
        return tuple(options)

    def histogram(self, bad):
        domains = self.domains.copy()
        tables = self.baseline.copy()
        if bad is not None:
            j,site = bad
            if j in self.wire_of:
                name,t,a,b = self.wire_of[j]
                assert site in (a,b)
                domains[name] = self.ring(name,t,site)
            if j in self.block_of:
                b = self.block_of[j]
                tables[b] = self.table(b,domains,bad)
        out = Counter()
        for opts in product(*(domains[v] for v in range(1,self.h+1))):
            outside = sum(opts)
            parity = (outside & self.help_mask).bit_count()%2
            even,odd = (0,1) if parity else (1,0)
            for (ext_mask,_,_,_),table in zip(self.blocks,tables,strict=True):
                a,b = table[outside & ext_mask]
                even,odd = even*a+odd*b,even*b+odd*a
                if not even and not odd:
                    break
            h = outside >> (self.d.parent.guard_copy-1) & 1
            if even:
                out[1,1^h] += even
            if odd:
                out[0,h] += odd
        return out


def corners():
    return tuple(tuple(-v if word >> (v-1) & 1 else v for v in (1,2,3)) for word in range(8))


def near_sectors():
    c = corners()
    ans = []
    for rows in ((c[0],), c[:-1]+c[:1], c, c+c):
        d = GuardDecoder(guarded_three_contact_source(rows,3))
        counter = OneDefectCounter(d)
        zero = counter.histogram(None)
        one = Counter()
        for bit in range(len(counter.labels)):
            one.update(counter.histogram(counter.labels[bit]))
        opt = min(literal_score(rows,x,3) for x in range(8))
        all_at_one = zero+one
        assert set(zero) == ({(1,1),(1,0)} if not opt else {(1,1)})
        assert set(all_at_one) == {(0,0),(0,1),(1,1)} | ({(1,0)} if opt <= 1 else set())
        assert zero[1,1] == 1
        for loc,up in product((0,1),(0,1)):
            z = d.decode(d.guard_island(loc,up))
            assert z.dense == (1^up,1^up^(loc==0)) and z.discrepancies == 2-up
        for x in range(8):
            z = d.decode(d.encode(x))
            f = literal_score(rows,x,3)
            assert z.word == x and z.cost == z.discrepancies == f and z.dense == (1,0)
        ans.append((len(rows), opt, len(counter.labels), dict(zero), dict(one)))
    return ans



def rounding_controls():
    rng = Random(81417)
    evaluated = printed_rows = 0
    for n,rows in ((3,corners()[:-1]+corners()[:1]),(3,corners()),(3,corners()*2),
                   (4,((1,2,3),(-1,-2,4),(2,-3,4)))):
        d = GuardDecoder(guarded_three_contact_source(rows,n))
        repairs = d.repairs
        graph,_ = repairs.split.prepare({})
        assert graph == repairs.graph
        ref = repairs.representative(d.parent.lift())
        factors = component_options(graph,ref,6)
        incidences = tuple(d.interactions())
        assert len(incidences) == len(repairs.split.masters) == 3*len(repairs.old.shared)
        for trial in range(220):
            chosen = ref
            for group,options in factors:
                if not trial % 3 or rng.randrange(15) == 0:
                    chosen = (chosen & ~group) | rng.choice(options)
            rounded = d.decode(chosen)
            raw = graph.old_word(chosen)
            old = repairs.printed.decode(raw)
            true_positions = []
            for packet,ports in zip(repairs.old.packets,repairs.logical,strict=True):
                literal = [((raw >> i)&1) ^ flip for i,(_,flip) in zip(ports,packet,strict=True)]
                assert sum(literal) == 1
                true_positions.append(literal.index(1))
            cost = sum(w for v,j,i,b,w in incidences if ((old >> v)&1) != (b^(true_positions[j]==i)))
            assert cost+rounded.inactive == rounded.cost
            assert len(rounded.failed) == literal_score(rows,rounded.word,n) <= rounded.cost
            assert rounded.cost <= rounded.inactive+d.factor*rounded.discrepancies
            assert rounded.discrepancies == repairs.split.defects(raw).bit_count()
            assert rounded.helper_ones <= rounded.wire_discrepancies
            assert (rounded.helper_ones ^ rounded.wire_discrepancies) % 2 == 0
            if trial % 43 == 0:
                assert literal_score(repairs.split.source.clauses,raw,repairs.split.source.variables) == 0
                printed_rows += len(repairs.split.source.clauses)
            evaluated += 1
    return evaluated,printed_rows


def flat_controls():
    rng = Random(92613)
    sizes = []
    for k,blocks in ((1,1),(4,1),(8,1),(8,2)):
        rows,n = flat_no_formula(k,blocks=blocks)
        d = GuardDecoder(guarded_three_contact_source(rows,n))
        tested = 1<<n if n <= 14 else 1500
        for j in range(tested):
            word = j if n <= 14 else rng.getrandbits(n)
            assert literal_score(rows,word,n) == k*blocks
        occurrences,central = [],0
        for offset in range(0,len(rows),8*k):
            v = rows[offset][0]
            central |= 1 << (v-1)
            occurrences.extend([(1,0,0)]*k + [(0,0,0)]*(7*k))
        result = d.decode(d.active_profile(central,occurrences))
        assert (result.inactive,result.discrepancies,result.cost,len(result.failed)) == (0,blocks,k*blocks,k*blocks)
        if k >= 4:
            assert d.factor == k
        assert result.helper_ones == result.wire_discrepancies == blocks
        check = d.decode(d.encode(central))
        assert check.word == central and len(check.failed) == check.cost == k*blocks
        sizes.append((k,blocks,n,len(rows),tested,result.cost,result.discrepancies))
    return sizes


def contracted_mean(d,beta,weighted=True):
    """Sum each actual K4, then use integer binary factor elimination on its neighboring wire masters."""
    from mean_cut_of_uniform_perfect_words import eliminate
    from math import prod
    old = d.repairs.old
    shared = set(old.shared)
    factors = []
    maxcost = 0
    for j,packet in enumerate(old.packets):
        scope = tuple(v for v,_ in packet if v in shared)
        w = d.weights[j] if weighted else 1
        ceiling = w*len(scope)
        maxcost += ceiling
        table = {}
        for bits in product((0,1),repeat=len(scope)):
            at = dict(zip(scope,bits,strict=True))
            losses = [sum(w for i,(v,b) in enumerate(packet) if v in at and at[v] != (b^(i==chosen)))
                      for chosen in range(3)]
            weights = [1 << (beta*(ceiling-loss)) for loss in losses]
            table[bits] = sum(weights),sum(loss*weight for loss,weight in zip(losses,weights,strict=True))
        factors.append((scope,table))
    for v in d.clause_guards:
        factors.append(((v,),{(0,):(1,1),(1,):(1 << beta,0)}))
        maxcost += 1
    width = 0
    while shared:
        neigh = {v:set() for v in shared}
        for scope,_ in factors:
            for v in scope:
                neigh[v].update(scope)
        v = min(shared,key=lambda site:(len(neigh[site]),site))
        width = max(width,len(neigh[v]))
        factors = eliminate(factors,v)
        shared.remove(v)
    z = prod(t[()][0] for _,t in factors)
    mu = sum(Fraction(t[()][1],t[()][0]) for _,t in factors)
    return Fraction(z,1 << (beta*maxcost)),mu,width


def thermal_controls():
    d = GuardDecoder(guarded_three_contact_source(((1,2,3),),3))
    z,mu,width = contracted_mean(d,0)
    assert z == 3**26*2**18
    assert mu == Fraction(len(d.clause_guards)+sum(w for *_,w in d.interactions()),2)
    z,mu,width = contracted_mean(d,256)
    assert z > 12 and mu > 0 and mu < Fraction(1,1 << 246)
    result = [(1,width,round(float(mu*(1 << 256)),3))]
    # Compare the first positive coefficient with independent fixed-error enumeration.
    c = OneDefectCounter(d)
    ground = c.histogram(None)[1,0]
    assert ground == 12
    assert Fraction(0) < (z-ground)*(1 << 256) < (1 << 12)
    n = 3
    no = GuardDecoder(guarded_three_contact_source(corners(),n))
    z,mu,width = contracted_mean(no,256)
    assert 1 <= mu < 1+Fraction(1,1 << 236)
    result.append((8,width,round(float((mu-1)*(1 << 256)),3)))
    # All-size entropy estimates, with conservative elementary rational logarithm bounds.
    correction = Fraction(36,256)+Fraction(108,1 << 24)
    assert 1+13+correction < Fraction(224,15)
    assert 13+correction-224*Fraction(3,32) < -7
    assert 7+Fraction(3,4)+correction+4-224*Fraction(3,32) < -9
    return result


def measurement_controls():
    from rounding_partly_active_guarded_matchings import DefectBudget
    cases = []
    all_rows = 0
    base = corners()
    family,body = marked_family(2)
    for rows,optimum in ((base[:-1]+base[:1],0),(base,1),(base*2,2)):
        d = GuardDecoder(guarded_three_contact_source(rows,3))
        best = min(range(8),key=lambda x:literal_score(rows,x,3))
        candidates = [d.repairs.representative(d.parent.lift()),d.encode(best),
                      *(d.guard_island(v,h) for v,h in product((0,1),(0,1)))]
        for cap in (0,1,2):
            b = DefectBudget(d,cap)
            for k,mode in enumerate(("first","second","common")):
                query = b.query(mode)
                signs = (1,)*len(query)
                nested = recoded_predicates(b.clauses,b.variables,query,signs,0)
                actual = set()
                for matched in candidates:
                    raw = d.repairs.graph.old_word(matched)
                    word = b.extension(raw)
                    result = d.decode(matched)
                    legal = result.discrepancies <= cap
                    assert (literal_score(b.clauses,word,b.variables) == 0) == legal
                    trit = checksum(word,b.variables,query,signs,0)
                    one,two = result.dense
                    assert trit == (one,two,(1^one)+(1^one^two))[k]
                    if legal:
                        actual.add(trit)
                    # Literal extension of the two nested old predicates.
                    n = b.variables
                    vals = [((word | (1<<n)) & row).bit_count()%2 for row in query]
                    extended = word | sum(v << (n+j) for j,v in enumerate(vals))
                    masks = [(row % (1 << n)) | (1 << (n+j)) for j,row in enumerate(query)]
                    width,bits = extend_xors(n+len(query),extended,masks)
                    state = 0
                    bits |= 1 << (width+3)
                    for j,v in enumerate(vals,1):
                        state = (state+v)%3
                        bits |= 1 << (width+3+3*j+state)
                    assert [not literal_score(cs,bits,width+3+3*(len(query)+1)) for cs in nested] == [
                        legal and trit < 2,legal and trit == 0]
                    all_rows += len(b.clauses)+sum(map(len,nested))
                digit = min(actual)
                expected = ((int(not cap),int(not cap and optimum>0),int(cap < min(optimum,2))))[k]
                assert digit == expected
                for decorated in (False,True):
                    choices = (k%2,k//2,int(digit==2),int(digit>0))
                    native = family.native(choices,decorated)
                    received = read_endpoint_word(native.row,binary_endpoint_probes(family,decorated)[:2])
                    assert received == k
                    lo,hi = digit_intervals(native.rows,len(native.invert),sum(native.invert))[digit]
                    estimate = (lo+hi)/2
                    assert (hi-lo)/2 <= ACCURACY
                    assert sum(estimate >= cut for cut in fixed_category_cuts(native,len(family.source(choices)),body)) == digit
                    cases.append((optimum,cap,mode,decorated,digit,native.rows))
    return len(cases),all_rows,sorted(set(r[-1] for r in cases))


if __name__ == "__main__":
    print("exhaustive zero- and one-defect signatures",near_sectors(),flush=True)
    print("rounding and single-port Hamiltonian terms",rounding_controls(),flush=True)
    print("sharp flat-loss NO sources",flat_controls(),flush=True)
    print("exact thermal means at the original activity",thermal_controls(),flush=True)
    print("emitted budgets, common checks and original numerical records",measurement_controls(),flush=True)
