"""Exercise syndrome-only products, short cycle tests, anchored tests and native words."""

from collections import deque
from fractions import Fraction
from itertools import combinations
from math import ceil, cos, pi, sin
from random import Random

from check_phase_pairs_and_passive_records_on_one_signed_chain import code_for
from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import transformed
from decoding_short_star_syndromes_for_phase_pair_products import (
    ShortStarReader, odd_dependency, row_sum, stress_walk,
)
from reading_a_named_boolean_word_from_four_residue_star_sums import SignedFourChecks
from recovering_signed_five_row_paths import recover_printed_junctions
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word
from synthesizing_pauli_clause_updates import binary_system, parity


def peeler_checks(rng):
    # The first ten coordinates form a cycle of shared sites, with 58 private
    # sites per pivot. The extra high bits are independent signed carry data.
    rows = []
    for i in range(10):
        scope = ((1 << 58) - 1) << (10 + 58*i)
        scope |= (1 << i) | (1 << ((i+1) % 10))
        rows.append(scope | (rng.getrandbits(7) << 590))
    reader = ShortStarReader(rows, 590)
    for label in range(1 << len(rows)):
        u = row_sum(rows, label)
        s = rng.getrandbits(597)
        assert reader.read(s, s^u, label.bit_count()) == (-1)**parity(label)
        assert reader.read(s, s^u^(1 << 597), len(rows)) is None
        noise = sum(1 << i for i in rng.sample(range(590), 5))
        chosen, leftover = reader.peel(u^noise, threshold=51)
        assert chosen == label and leftover == noise
    return 1 << len(rows)


def cycle_tests():
    seen = 0
    for n in (3, 5, 7, 9):
        # Quotient by the all-ones dependency, in independent coordinates.
        rows = [1 << i for i in range(n-1)] + [(1 << (n-1)) - 1]
        witness = odd_dependency(rows)
        assert witness == (1 << n)-1
        for cap in range(1, n//2+1):
            signs = {row_sum(rows, e): parity(e) for e in range(1 << n) if e.bit_count() <= cap}
            walk = stress_walk(rows, witness, cap)
            length = ceil(n/cap)
            assert len(walk)-1 == length and walk[-1] == 0
            assert sum(signs[a^b] for a,b in zip(walk, walk[1:])) % 2
            distances = {(0, 0): 0}
            queue = deque([(0, 0)])
            while (0, 1) not in distances:
                v, bit = queue.popleft()
                for delta, sign in signs.items():
                    new = (v^delta, bit^sign)
                    if new not in distances:
                        distances[new] = distances[(v, bit)]+1
                        queue.append(new)
            assert distances[(0, 1)] == length
            if length > 3:
                assert all(signs[v]^signs[w] == signs[v^w]
                           for v,w in combinations(signs, 2) if v^w in signs)
            # A negative cycle gauged to one negative closing edge.
            target = [1]*(length-1)+[-1]
            means = [0]*length
            for break_at in range(length):
                labels = [1]
                for i in range(length-1):
                    labels.append(labels[-1]*target[i]*(-1 if i==break_at else 1))
                for i in range(length):
                    means[i] += target[i]*labels[i]*labels[(i+1)%length]
            assert means == [length-2]*length
            vectors = [(cos(pi*i/length), sin(pi*i/length)) for i in range(length)]
            for i in range(length):
                dot = sum(x*y for x,y in zip(vectors[i], vectors[(i+1)%length]))
                assert abs(target[i]*dot-cos(pi/length)) < 1e-12
            seen += 1
    assert odd_dependency([1,2,1,2]) is None
    return seen


def anchored_trials(rng):
    n = 7
    rows = [1 << i for i in range(n-1)] + [(1 << (n-1))-1]
    size = 1 << (n-1)
    pmax = Fraction(n-1, n)
    seen = 0
    for character in (None, 0, size-1):
        signs = [rng.choice((-1,1)) if character is None else (-1)**parity(s&character)
                 for s in range(size)]
        law = [Fraction(sum(signs[s]*(-1)**parity(s&x) for s in range(size)),size)**2
               for x in range(size)]
        agreements = [Fraction(sum(parity(a&x) for a in rows),n) for x in range(size)]
        assert max(agreements) == pmax
        distribution = {0: 1}
        for k in range(1, 4):
            updated = {}
            for e,count in distribution.items():
                for i in range(n):
                    for mask in (e, e^(1 << i)):
                        updated[mask] = updated.get(mask,0)+count
            distribution = updated
            errors = sum(count*sum(signs[s]*signs[s^row_sum(rows,e)] != (-1)**parity(e)
                                   for s in range(size)) for e,count in distribution.items())
            rate = Fraction(errors, size*(2*n)**k)
            moment = sum(weight*p**k for weight,p in zip(law,agreements))
            assert rate == (1-moment)/2 and moment <= pmax**k
            if character == size-1:
                assert moment == pmax**k
            seen += 1
    return seen


def graph_rows(n):
    if n < 61 or not n%2:
        raise ValueError("this simple 60-regular control requires an odd order at least 61")
    def edge(start, step):
        return n + 1 + 30*(start%n) + step-1
    return [(v+1 if step <= 15 else -(v+1), edge(v,step), -edge(v-step,step))
            for v in range(n) for step in range(1,31)]


def cut_reader(scopes, variable_count, observation):
    incidence = [[] for _ in range(variable_count)]
    for i,scope in enumerate(scopes):
        while scope:
            bit = scope & -scope
            incidence[bit.bit_length()-1].append(i)
            scope ^= bit
    neighbors = [[] for _ in scopes]
    for j,(a,b) in enumerate(incidence):
        visible = (observation >> j)&1
        neighbors[a].append((b,visible))
        neighbors[b].append((a,visible))
    values = {0:0}
    queue = deque([0])
    while queue:
        a = queue.popleft()
        for b,visible in neighbors[a]:
            desired = values[a]^visible
            if b not in values:
                values[b] = desired
                queue.append(b)
            elif values[b] != desired:
                raise ValueError("the observation is outside the cut space")
    assert len(values) == len(scopes)
    ans = sum(v << i for i,v in values.items())
    return ans if 2*ans.bit_count() < len(scopes) else ans^((1 << len(scopes))-1)


def physical_control(n, rng):
    results = []
    for decorated in (False, True):
        packets = print_native(graph_rows(n),decorated)[2]
        hidden,_ = transformed([row for packet in packets for row in packet],rng)
        source,kind,mapping = recover_printed_junctions(hidden)
        model = SignedFourChecks(source)
        code = code_for(model)
        assert code.dimension == n-1
        all_pivots = (1 << n)-1
        assert odd_dependency(code.rows) == all_pivots
        exact_reader = ShortStarReader(code.rows, code.variables)
        for count in (1, 3, 5, n//4, n//2):
            chosen = sum(1 << i for i in rng.sample(range(n),count))
            syndrome = row_sum(code.rows,chosen)
            s = row_sum(code.rows,rng.getrandbits(n))
            assert cut_reader(code.binary,code.variables,syndrome) == chosen
            if count <= 5:
                assert exact_reader.read(s,s^syndrome,count) == (-1)**parity(chosen)
        walk = stress_walk(code.rows,all_pivots,5)
        assert walk[-1] == 0 and len(walk)-1 == ceil(n/5)
        assert sum(exact_reader.read(a,b,5) < 0 for a,b in zip(walk,walk[1:])) % 2
        # One missed star is the optimum of the even code. All-even inputs
        # attain it. Use only the received pair signs to fix the free bits.
        colors,_ = binary_system([(a,int(i!=0)) for i,a in enumerate(code.binary)],code.variables)
        assert colors is not None
        names = {v:i for i,v in enumerate(model.sites)}
        constraints = [((1 << names[abs(a)]) ^ (1 << names[abs(b)]),1^(a<0)^(b<0))
                       for _,a,b in model.model.rows]
        fill,_ = binary_system(constraints,code.variables)
        assert fill is not None
        named = {v:2*((colors>>i)&1) for v,i in names.items()}
        assert list(model.profile(named).values()).count(2) == n-1
        cost,word = model.round_word(named,fill={v:(fill>>i)&1 for v,i in names.items()})
        _physical_word(hidden,source,kind,mapping,word,cost)
        assert cost == 0
        results.append((len(hidden),cost,n-1,len(walk)-1))
    return results


if __name__ == "__main__":
    rng = Random(930187)
    print("Augmented syndrome reads with five damaged-site controls",peeler_checks(rng),flush=True)
    print("Exact shortest failed cycles, sign and planar completions",cycle_tests(),flush=True)
    print("Anchored product errors and exact global moment optima",anchored_trials(rng),flush=True)
    for n in (61,73):
        print("Literal rows, native loss, attainable ones, audit length",physical_control(n,rng),flush=True)
