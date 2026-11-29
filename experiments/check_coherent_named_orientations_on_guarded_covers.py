"""Coherent oracle entries, exact passage probabilities, and the public weighted gate readout."""

from fractions import Fraction
from itertools import product
from random import Random

from check_named_incidence_queries_on_guarded_covers import loss
from coherent_named_orientations_on_guarded_covers import (
    PairedDictionary, coherent_pair_parity, flat_paired_cover, flat_partial_word, fixed_word_pass_table,
    measured_offsets, pass_kernel, public_gate_word, swap_old_word, switch_span)
from local_terms_on_guarded_matching_covers import MacroCover, incidence_cover, source_clauses
from named_incidence_queries_on_guarded_covers import Incidences
from physical_gibbs_comparisons_on_signed_matching_sources import guarded_three_contact_source
from rounding_partly_active_guarded_matchings import GuardDecoder, GuardInteractions


def shuffled_dictionary(cover, seed):
    s = len(cover[0][0])
    rng = Random(seed)
    def permutation():
        names = list(range(s))
        rng.shuffle(names)
        return tuple(names)
    return PairedDictionary(cover,[permutation() for _ in range(3)],
                            [permutation() for _ in cover])


def query_controls(dictionary):
    entries = phases = 0
    group = 1<<dictionary.pairs
    length = 1<<(dictionary.sheets-1).bit_length()
    for tau in range(group):
        oracle = Incidences(dictionary.actual_cover(tau))
        for j,i,t,inverse in product(range(oracle.types),range(3),range(oracle.sheets),(False,True)):
            k,a,b = dictionary.replies(j,i,t,inverse)
            reply = oracle.read(j,i,t,inverse)
            assert reply == (b if tau>>k&1 else a)
            entries += 1
        for k in range(dictionary.pairs):
            address,character,correction = dictionary.phase_address(k)
            reply = oracle.read(*address)
            for z in range(length):
                sign = (((z^reply)&character).bit_count() ^ (z&character).bit_count() ^ correction)&1
                assert sign == tau>>k&1
                phases += 1
    return entries,phases


def orbit_controls():
    s = 4
    base = flat_paired_cover(s)
    dictionary = shuffled_dictionary(base,3529)
    rows = source_clauses(base)
    assert len(MacroCover(base).ball((0,),None,old_only=True)) == len(rows)+3*s
    scores = [loss(rows,w) for w in range(1<<(3*s))]
    pairs = dictionary.pairs
    count = 1<<pairs
    passed = fixed_word_pass_table(scores,pairs,len(rows))
    for w in range(len(scores)):
        assert sum(scores[swap_old_word(w,t,pairs)] for t in range(count)) == 8*count
    assert max(m.bit_count() for m in passed) == count//2
    for k in range(pairs):
        mask = sum(1<<t for t in range(count) if t>>k&1)
        assert max((m&mask).bit_count() for m in passed) == 16
        assert max((m&~mask).bit_count() for m in passed) == 16
    grid = 0
    complete_matchings = 0
    for tau in range(count):
        actual = source_clauses(dictionary.actual_cover(tau))
        distribution = measured_offsets(dictionary,tau,{2:1,8:1})
        assert sum(distribution)==1
        for y,prob in enumerate(distribution):
            w = dictionary.named_word(swap_old_word(68,y,pairs))
            value = loss(actual,w)
            assert value == scores[swap_old_word(68,y^tau,pairs)]
            assert (value,prob) in ((4,Fraction(1,32)),(12,0))
            grid += 1
        parities = [coherent_pair_parity(dictionary,tau,i) for i in range(2)]
        assert parities == [((tau>>k)^(tau>>(k+2)))&1 for k in range(2)]
        for q in range(3):
            word = flat_partial_word(dictionary,parities[:q])
            assert loss(actual,word) == 4*(2-q)
        if tau in (0,9,37,63):
            decoder = GuardDecoder(guarded_three_contact_source(actual,3*s))
            for q in (1,2):
                word = flat_partial_word(dictionary,parities[:q])
                matching = decoder.encode(word)
                output = decoder.decode(matching)
                projected = decoder.repairs.printed.decode(decoder.repairs.graph.old_word(matching))
                assert public_gate_word(projected,3*s) == output.word == word
                assert output.cost == len(output.failed) == 4*(2-q)
                complete_matchings += 1
    rng = Random(5272)
    forms = 0
    for q in (0,1,2,3):
        support = [a for a in range(count) if a.bit_count()<=q]
        assert len(support) == switch_span(pairs,q)
        for w in (0,5,68,85,273,1365):
            cs = [rng.randrange(1,5) for _ in support]
            kernel = pass_kernel(passed[w],pairs,support)
            quadratic = sum(x*y*kernel[i][j] for i,x in enumerate(cs) for j,y in enumerate(cs))
            law = measured_offsets(dictionary,0,dict(zip(support,cs,strict=True)))
            assert sum(law[g] for g in range(count) if passed[w]>>g&1) == Fraction(quadratic,count*sum(x*x for x in cs))
            forms += 1
    print("all 4096 fixed words have switched mean 8; best zero- or one-classical-query passage 1/2")
    print(grid,"true sign/output scores, one coherent lookup passes surely at loss 4;",
          complete_matchings,"full matchings and",forms,"Walsh forms")
    return dictionary


def gate_controls():
    degree = 8
    repeated = ((1,2,3),)*degree
    decoder = GuardDecoder(guarded_three_contact_source(repeated,3))
    matching = decoder.active_profile(0,[(1,0,0)]*degree)
    split_word = decoder.repairs.graph.old_word(matching)
    projected = decoder.repairs.printed.decode(split_word)
    gate = public_gate_word(projected,3)
    decoded = decoder.decode(matching)
    assert (gate,decoded.cost,loss(repeated,gate)) == (0,degree//2,degree)
    # Draw actual binary and ternary register settings near a zero-energy printed word.
    base = flat_paired_cover(4)
    canonical = PairedDictionary(base)
    parities = [0,0]
    rows = source_clauses(base)
    p = guarded_three_contact_source(rows,12)
    factors = GuardInteractions(p)
    raw = p.lift(flat_partial_word(canonical,parities))
    selected = []
    for pack in factors.source.packets:
        chosen, = (i for i,(v,sgn) in enumerate(pack) if (raw>>v&1)^sgn)
        selected.append(chosen)
    rng = Random(9724)
    terms = list(factors.interactions())
    states = 0
    for n in (0,1,2,8,32,128):
        for _ in range(8):
            binary = raw
            ternary = selected.copy()
            for _ in range(n):
                if rng.randrange(2):
                    binary ^= 1<<rng.choice(factors.source.shared)
                else:
                    ternary[rng.randrange(len(ternary))] = rng.randrange(3)
            cost = sum(1-(binary>>g&1) for g in factors.clause_guards)
            cost += sum(w for v,packet,i,sign,w in terms
                        if (binary>>v&1) != (sign ^ (ternary[packet]==i)))
            assert loss(rows,public_gate_word(binary,12)) <= 2*cost
            states += 1
    print("public gate bound sharp at 8 losses/4 energy;",states,"complete thermal register controls")


if __name__ == "__main__":
    d = orbit_controls()
    seed = incidence_cover(1,4,True,Random(110))
    other = shuffled_dictionary(seed,602)
    totals = [query_controls(model) for model in (d,other)]
    print(sum(a for a,_ in totals),"named forward/inverse replies,",sum(b for _,b in totals),"literal phase responses")
    gate_controls()
