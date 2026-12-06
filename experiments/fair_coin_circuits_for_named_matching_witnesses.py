"""Isolation circuits with ordinary fair input wires, shared NOTs and checked abstention."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import permutations
from random import Random

from check_residue_and_shared_inverters_on_clique_permissions import layer_inverter
from check_shared_negations_on_matching_products import negations, pack
from circuit_degrees_on_a_linear_sketch_syndrome import Circuit
from forced_changes_of_named_bipartite_matching_witnesses import (
    compiled_selector, facet_chain, mask_of, matching_face,
)


def invert_all(target, wires):
    """Compute the opposite permission for each wire in one shared copy of the inverter."""
    if not wires:
        return []
    inv, indices = layer_inverter(len(wires), list(range(len(wires)+1)))
    remap = list(wires)
    for table, parents in inv.gates:
        remap.append(target.gate(table, [remap[i] for i in parents]))
    return [remap[i] for i in indices]


def clip_two(circuit, wires):
    one = two = circuit.gate(0, ())
    for w in wires:
        two = circuit.gate(14, (two, circuit.gate(8, (one,w))))
        one = circuit.gate(14, (one,w))
    return one, two


def decode_singletons(circuit, buckets, words, N):
    flags = [clip_two(circuit, bucket) for bucket in buckets]
    if len(flags) == 1:
        chosen = [circuit.gate(1, (flags[0][1],))]
    else:
        complements = invert_all(circuit, [w for pair in flags for w in pair])
        chosen = []
        no_previous = circuit.gate(1, ())
        for k, (one, two) in enumerate(flags):
            singleton = circuit.gate(8, (one, complements[2*k+1]))
            chosen.append(circuit.gate(8, (no_previous, singleton)))
            empty_or_tied = circuit.gate(14, (complements[2*k], two))
            no_previous = circuit.gate(8, (no_previous, empty_or_tied))
    outputs = []
    for edge in range(N):
        hits = []
        for bucket, use in zip(buckets,chosen):
            options = [w for w, m in zip(bucket,words) if (m >> edge) & 1]
            hits.append(circuit.gate(8, (use, circuit.fold(14,options,0))))
        outputs.append(circuit.fold(14, hits, 0))
    return outputs


def binary_threshold(circuit, bits, threshold):
    """Unsigned binary integer >= a fixed threshold, using only positive input wires."""
    if threshold == 0:
        return circuit.gate(1, ())
    if threshold >= 1 << len(bits):
        return circuit.gate(0, ())
    output = circuit.gate(1, ())
    for i, bit in enumerate(bits):
        table = 8 if (threshold >> i) & 1 else 14
        output = circuit.gate(table, (bit, output))
    return output


def raw_scale_circuit(n, trials=1, sound=True):
    """Draw scales monotonically and thin each named available witness with independent coins."""
    words = [mask_of(p) for p in permutations(range(n))]
    N = n*n
    levels = 1+(len(words)-1).bit_length()
    scale_bits = levels.bit_length()
    per_trial = scale_bits + levels*len(words)
    circuit = Circuit(N + trials*per_trial)
    present = [circuit.fold(8,(e for e in range(N) if (m >> e) & 1),1) for m in words]
    buckets = []
    for t in range(trials):
        base = N+t*per_trial
        scale = list(range(base,base+scale_bits))
        # The integer scale chooses between 0 and levels initial one bits.
        boundaries = [binary_threshold(circuit, scale, levels-j) for j in range(levels+1)]
        bucket = []
        for i, valid in enumerate(present):
            start = base+scale_bits+i*levels
            tail = valid
            candidates = [circuit.gate(8, (tail,boundaries[0]))]
            for j in range(1,levels+1):
                tail = circuit.gate(8, (tail,start+j-1))
                candidates.append(circuit.gate(8, (tail,boundaries[j])))
            bucket.append(circuit.fold(14, candidates, 0))
        buckets.append(bucket)
    if sound:
        outputs = decode_singletons(circuit,buckets,words,N)
    elif trials == 1:
        outputs = [circuit.fold(14,(w for w,m in zip(buckets[0],words) if (m >> e) & 1),0)
                   for e in range(N)]
    else:
        raise ValueError("the unchecked experiment uses one group")
    return circuit, outputs


def toeplitz_label(b, diagonal, offset, code):
    result = offset
    for i in range(b):
        for j in range(b):
            result ^= (((diagonal >> (b-1+i-j)) & (code >> j) & 1) << i)
    return result


def library(n, seed_bits, trials, rng):
    """Precompute independently drawn affine Toeplitz hash tables for this finite control."""
    words = [mask_of(p) for p in permutations(range(n))]
    b = 1+(len(words)-1).bit_length()
    reservoir = []
    for _ in range(1 << seed_bits):
        tape = []
        for _ in range(trials):
            diagonal = rng.getrandbits(2*b-1)
            offset = rng.getrandbits(b)
            tape.append(tuple(toeplitz_label(b,diagonal,offset,i) for i in range(len(words))))
        reservoir.append(tape)
    return words, b, reservoir


def rank_table(n, seed_bits, words, b, reservoir):
    N = n*n
    trials = len(reservoir[0])
    ranks, answers = [], []
    pass_counts = defaultdict(int)
    for seed, tape in enumerate(reservoir):
        for g in range(1 << N):
            feasible = [i for i,m in enumerate(words) if not m & ~g]
            j = 1+(len(feasible)-1).bit_length() if feasible else 0
            captured = [[i for i in feasible if value[i] < (1 << (b-j))] for value in tape]
            clipped = sum(min(2,len(s)) for s in captured)
            ranks.append((2*trials+1)*(j+seed.bit_count())+clipped)
            winner = next((words[s[0]] for s in captured if len(s) == 1), 0)
            answers.append(winner)
            if feasible:
                pass_counts[g] += bool(winner)
    assert len(ranks) == 1 << (N+seed_bits)
    return ranks, answers, pass_counts


def compile_by_rank(inputs, N, ranks, answers):
    """Positive minterms on constant-rank sets with one charged shared rank decoder."""
    circuit = Circuit(inputs)
    positive = {0:circuit.gate(1, ())}

    def term(key):
        if key not in positive:
            bit = key & -key
            positive[key] = circuit.gate(8, (term(key ^ bit), bit.bit_length()-1))
        return positive[key]

    minimal = defaultdict(list)
    born = defaultdict(list)
    comparisons = 0
    for key, value in enumerate(ranks):
        bits = key
        redundant = False
        earlier_output = 0
        while bits:
            bit = bits & -bits
            parent = key ^ bit
            assert ranks[parent] <= value
            if ranks[parent] == value:
                assert not (answers[parent] & ~answers[key])
                earlier_output |= answers[parent]
                redundant = True
            comparisons += 1
            bits ^= bit
        if not redundant:
            minimal[value].append(key)
        new_bits = answers[key] & ~earlier_output
        while new_bits:
            bit = new_bits & -new_bits
            born[value,bit.bit_length()-1].append(key)
            new_bits ^= bit
    levels = sorted(minimal)
    threshold = circuit.gate(0, ())
    at_least = []
    for value in reversed(levels):
        layer = circuit.fold(14,(term(k) for k in minimal[value]),0)
        threshold = circuit.gate(14,(threshold,layer))
        at_least.append(threshold)
    at_least.reverse()
    below_next = invert_all(circuit,at_least[1:]) + [circuit.gate(1, ())]
    outputs = []
    for e in range(N):
        layers = []
        for value, gate in zip(levels,below_next):
            emit = circuit.fold(14,(term(k) for k in born[value,e]),0)
            layers.append(circuit.gate(8,(gate,emit)))
        outputs.append(circuit.fold(14,layers,0))
    return circuit, outputs, len(levels), comparisons


def check_compact(n, seed_bits, trials):
    words, b, pool = library(n,seed_bits,trials,Random(12675))
    ranks, expected, pass_counts = rank_table(n,seed_bits,words,b,pool)
    N = n*n
    circuit, outputs, levels, comparisons = compile_by_rank(N+seed_bits,N,ranks,expected)
    inverted = negations(circuit)
    assert len(inverted) == (levels-1).bit_length()
    signatures = []
    for start in range(0,len(ranks),256):
        keys = list(range(start,min(len(ranks),start+256)))
        table = circuit.evaluate(pack(keys,N+seed_bits),(1 << len(keys))-1)
        for j, key in enumerate(keys):
            w = sum(((table[o] >> j) & 1) << e for e,o in enumerate(outputs))
            g = key & ((1 << N)-1)
            assert w == expected[key]
            assert not w or (w in words and not w & ~g)
            signatures.append(tuple((table[o] >> j) & 1 for o in inverted))
    def report(graph):
        return next(s for s in range(1 << seed_bits) if expected[(s << N) | graph])
    def selector(side, graph):
        word = expected[(report(graph) << N) | graph]
        return tuple(((word >> (side*i)) & ((1 << side)-1)).bit_length()-1 for i in range(side))
    charges = set()
    for graph, _ in facet_chain(n,selector):
        seed = report(graph)
        charges.add((seed,signatures[(seed << N) | graph]))
    assert len(charges) == (n-1)**2+1
    without_coin_weight = [value - (2*trials+1)*(key >> N).bit_count()
                           for key,value in enumerate(ranks)]
    unpaid_drops = sum(without_coin_weight[k] > without_coin_weight[k | (1 << i)]
                       for k in range(len(ranks)) for i in range(N,N+seed_bits) if not (k >> i) & 1)
    assert unpaid_drops
    return (n, seed_bits, trials, len(ranks), comparisons, levels, len(inverted),
            len(circuit.gates), Fraction(min(pass_counts.values()),1 << seed_bits),
            len(charges), unpaid_drops)


def check_raw():
    n = 2
    N = 4
    words = [mask_of(p) for p in permutations(range(n))]
    results = []
    for t,sound in ((1,False),(1,True),(2,True)):
        circuit, outputs = raw_scale_circuit(n,t,sound)
        coins = circuit.inputs-N
        scores = defaultdict(int)
        invalid = 0
        for start in range(0,1 << circuit.inputs,512):
            keys = list(range(start,min(start+512,1 << circuit.inputs)))
            values = circuit.evaluate(pack(keys,circuit.inputs),(1 << len(keys))-1)
            for i,k in enumerate(keys):
                graph = k & 15
                actual = sum(((values[o] >> i) & 1) << e for e,o in enumerate(outputs))
                if actual in words and not actual & ~graph:
                    scores[graph] += 1
                elif actual:
                    invalid += 1
        assert bool(invalid) == (not sound)
        full = (1 << circuit.inputs)-1
        values = circuit.evaluate([(full >> i) & 1 for i in range(circuit.inputs)],1)
        output = sum(values[w] << e for e,w in enumerate(outputs))
        assert output == (0 if sound else 15)
        for g in range(16):
            m = sum(not w & ~g for w in words)
            if not m:
                assert not scores[g]
                continue
            one_trial = Fraction()
            for x in range(4):
                p = Fraction(1, 1 << max(0,2-x))
                one_trial += m*p*(1-p)**(m-1)/4
            assert Fraction(scores[g],1 << coins) == 1-(1-one_trial)**t
        results.append((t,sound,coins,len(negations(circuit)),len(circuit.gates),invalid,
                        Fraction(min(scores[g] for g in range(16) if any(not w & ~g for w in words)),1 << coins)))
    return results


def guessed_inversions():
    """Guess actual inverter outputs with paid independent raw bits and check every mixed input."""
    n, N = 3, 9
    src, indicators, _, _ = compiled_selector(n)
    invs = negations(src)
    words = [mask_of(p) for p in permutations(range(n))]
    results = []
    for h in range(len(invs)+1):
        circuit = Circuit(N+h)
        remap = list(range(N))
        guessed = {w: N+i for i,w in enumerate(invs[:h])}
        for i, (table,parents) in enumerate(src.gates,N):
            if i in guessed:
                remap.append(guessed[i])
            else:
                remap.append(circuit.gate(table, [remap[w] for w in parents]))
        outputs = [remap[w] for w in indicators]
        num = 1 << (N+h)
        success = defaultdict(int)
        for start in range(0,num,256):
            keys = list(range(start,min(start+256,num)))
            values = circuit.evaluate(pack(keys,N+h),(1 << len(keys))-1)
            for j,key in enumerate(keys):
                g = key & ((1 << N)-1)
                w = sum(((values[o] >> j) & 1) << e for e,o in enumerate(outputs))
                success[g] += w in words and not w & ~g
        floor = min(success[g] for g in range(1 << N) if any(not w & ~g for w in words))
        assert floor >= 1 and len(negations(circuit)) == len(invs)-h
        results.append((h,len(negations(circuit)),num,Fraction(floor,1 << h)))
    return results


def hash_check():
    b = 3
    pairs = 0
    for i in range(1 << b):
        for j in range(i):
            counts = defaultdict(int)
            for d in range(1 << (2*b-1)):
                for o in range(1 << b):
                    counts[toeplitz_label(b,d,o,i),toeplitz_label(b,d,o,j)] += 1
            assert set(counts.values()) == {1 << (b-1)} and len(counts) == 1 << (2*b)
            pairs += sum(counts.values())
    return pairs


def paid_two_by_two():
    words = tuple(mask_of(p) for p in permutations(range(2)))
    circuit = Circuit(6)
    valid = [circuit.fold(8,(e for e in range(4) if (m >> e) & 1),1) for m in words]
    arms = [circuit.gate(8,(v,4+i)) for i,v in enumerate(valid)]
    outputs = [next(w for w,m in zip(arms,words) if (m >> e) & 1) for e in range(4)]
    keys = list(range(64))
    values = circuit.evaluate(pack(keys,6),(1 << 64)-1)
    paid = Counter()
    free = Counter()
    for k in keys:
        g = k & 15
        m = sum(((values[o] >> k) & 1) << e for e,o in enumerate(outputs))
        paid[g] += m in words and not m & ~g
    for g in range(16):
        live = [m if not m & ~g else 0 for m in words]
        free[g] = sum(a in words for a in (live[0],live[1],live[0] | live[1]))
    feasible = [g for g in range(16) if any(not m & ~g for m in words)]
    assert not negations(circuit)
    assert min(paid[g] for g in feasible) == 2 and min(free[g] for g in feasible) == 2
    return Fraction(1,2),Fraction(2,3)


def omit_one_face_rank():
    n, N, h = 3, 9, 2
    words = tuple(mask_of(p) for p in permutations(range(n)))
    ranks, outputs = [], []
    for s in range(4):
        for graph in range(512):
            j = max(0,matching_face(n,graph)[0])
            ranks.append(j-int(j>s))
            m = next((p for p in words if not p & ~graph),0)
            outputs.append(0 if s == j else m)
    circuit, wires, levels, comparisons = compile_by_rank(N+h,N,ranks,outputs)
    assert levels == 4 and len(negations(circuit)) == 2
    success = Counter()
    for start in range(0,len(ranks),256):
        keys = list(range(start,start+256))
        values = circuit.evaluate(pack(keys,N+h),(1 << len(keys))-1)
        for j,k in enumerate(keys):
            m = sum(((values[o] >> j) & 1) << e for e,o in enumerate(wires))
            assert m == outputs[k]
            success[k & 511] += bool(m)
    assert min(success[g] for g in range(512) if any(not p & ~g for p in words)) == 3
    return levels, comparisons, len(circuit.gates), Fraction(3,4)


if __name__ == "__main__":
    print("exact two-label Toeplitz hash pairs",hash_check())
    print("trials, sound, raw fair wires, NOTs, gates, invalid outputs, worst success",check_raw())
    for params in ((2,2,4),(3,3,8)):
        print("side, fair wires, trials, joint inputs, comparisons, levels, NOTs, gates, worst success, "
              "distinct charged pairs and unpaid drops",
              check_compact(*params))
    print("guessed wires, paid NOTs, graph/coin words, least valid probability",guessed_inversions())
    print("side-two raw monotone fairness and uncharged three-template mixture",paid_two_by_two())
    print("skipping a side-three face rank: levels, joint covers, gates, worst sound success",omit_one_face_rank())
