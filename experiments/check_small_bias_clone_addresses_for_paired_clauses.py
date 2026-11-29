"""Check every character, finite signed triangle and selected literal outputs of the sparse lift."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from random import Random

from hidden_population_symmetry_and_literal_majority import mean_independent_representatives, sparse_clone_print
from large_signed_classes_on_ordinary_gap_and_row_inputs import nae_latin_lift
from signed_population_classes_on_robust_row_inputs import loss
from small_bias_clone_addresses_for_paired_clauses import paired_gap_print, small_bias_steps, triple_addresses


def character(mask, x):
    return 1-2*((mask & x).bit_count() % 2)


def address_controls():
    total = words = resonances = 0
    for bits, rounds in ((2, 12), (2, 17), (4, 20), (4, 37), (6, 63), (8, 90)):
        size = 1 << bits
        steps, bound = small_bias_steps(bits, rounds)
        assert (steps, bound) == small_bias_steps(bits, rounds)
        addr = list(triple_addresses(bits, steps))
        assert len(addr) == size*rounds
        char_sums = [abs(sum(character(mask, s) for s in steps)) for mask in range(1, size)]
        actual = F(max(char_sums), rounds)
        assert actual <= bound
        for i, j in combinations(range(3), 2):
            diffs = Counter(x[i]^x[j] for x in addr)
            for mask in range(1, size):
                observed = abs(sum(count*character(mask, v) for v,count in diffs.items()))
                assert observed <= actual*len(addr)
                total += 1
        # A pairwise-perfect table can have a surviving pure cubic of full size.
        full = list(triple_addresses(bits, range(size)))
        # The map sends a low bit of a pair to its high bit, so mask 1 on T(s) reads mask 2 on s.
        assert all(character(3, a)*character(2, b)*character(1, c) == 1 for a,b,c in full)
        resonances += len(full)
        if bits == 2:
            signs = [tuple(character(1, (mask >> k) & 1) for k in range(size)) for mask in range(1 << size)]
            for a,b,c in product(signs, repeat=3):
                observed = sum(a[i] == b[j] == c[k] for i,j,k in addr)
                mu = [F(sum(seq),size) for seq in (a,b,c)]
                independent = (1+sum(x*y for x,y in combinations(mu,2)))/4
                assert abs(F(observed,len(addr))-independent) <= 3*actual/4
                words += 1
    return total, words, resonances


def printed_controls():
    rng = Random(3901)
    checks = passed = gaps = 0
    for source in ([(1,-2,3)], [(1,2,3),(-1,-2,-3)], [(1,2,3),(2,-3,-4),(-1,3,4)]):
        bits, rounds = 2, 17
        rows, _ = paired_gap_print(source,bits,rounds)
        rows = tuple(rows)
        size = 1 << bits
        steps, _ = small_bias_steps(bits, rounds)
        actual = F(max(abs(sum(character(mask,s) for s in steps)) for mask in range(1,size)), rounds)
        gadget = tuple(nae_latin_lift(source, 1))
        names = sorted({abs(v) for row in gadget for v in row})
        assert len(rows) == 4*len(source)*size*rounds
        graph = defaultdict(set)
        for row in rows:
            for v in map(abs,row):
                graph[v].update(map(abs,row))
        visited, pending = {next(iter(graph))}, [next(iter(graph))]
        while pending:
            extra = graph[pending.pop()]-visited
            visited.update(extra)
            pending.extend(extra)
        assert visited == set(graph)
        for _ in range(80):
            by_group = {v:[rng.randrange(2) for _ in range(size)] for v in names}
            word = {(v-1)*size+i+1:b for v,bs in by_group.items() for i,b in enumerate(bs)}
            expected = size*rounds*mean_independent_representatives(gadget,by_group)
            assert abs(loss(rows,word)-expected) <= F(3,8)*actual*len(rows)
            checks += 1
        for bits_word in product((0,1),repeat=len(names)):
            logical = dict(zip(names,bits_word))
            word = {(v-1)*size+i+1:logical[v] for v in names for i in range(size)}
            assert loss(rows,word) == size*rounds*loss(gadget,logical)
            passed += 1
    # Four OR rows per logical clause; a worst-case 7/64 base and 1/128 spectral error suffice.
    for bias in (F(1,128), F(1,256), F(1,1024)):
        assert F(7,64)/4-3*bias/8 > F(3,128)
        assert F(2,497)+39920*(F(1,1<<22)+F(1,1<<123)) < F(1,40)
        assert F(1,40) < F(3,64)-39920*F(1,1<<22)
        gaps += 1
    return checks, passed, gaps


if __name__ == "__main__":
    print("Nontrivial pair characters, all signed words, pure-cubic controls", address_controls())
    print("Mixed and uniform printed word losses, physical gap checks", printed_controls())
