"""Literal affine cosets, exact accepted atoms, factory exits and named native controls."""

from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from random import Random
from types import SimpleNamespace
from unittest.mock import patch

from balanced_native_witnesses_from_seven_windows import balanced_physical_layout
from check_sat_loss_at_five_row_junctions import literal_masks, loss
from check_xor_output_parity_path import small
from completing_balanced_physical_witnesses import (
    GrowingParityStage, UniformMaximumCorrection, affine_chain, named_orientation,
)
from passive_packet_perfect_sample import coin, weighted_index
from physical_bias_on_sparse_matching_chains import prepare_physical_draw
from retained_witnesses_for_exact_balanced_completion import AffineWitnesses, combination, partition_source
from uniformizing_scored_affine_witness_guides import (
    ScoredAffineUniform, full_sampler_from_scored_guide, tagged_coset_source,
)


class TableGuide:
    def __init__(self, weights):
        self.weights = tuple(weights)
        self.size = len(weights)
        self.origin = 4*self.size+1
        self.words = tuple(self.origin ^ ((i << 1) | (i.bit_count() % 2)) for i in range(self.size))
        self.probabilities = {x: F(w, sum(weights)) for x, w in zip(self.words, weights)}
        self.calls = 0
        self.scores = 0

    def draw(self, rng):
        self.calls += 1
        return self.words[weighted_index(self.weights, rng)]

    def score(self, word):
        self.scores += 1
        return self.probabilities.get(word, F(0))


def finite_law(weights, *, tv=False):
    guide = TableGuide(weights)
    m = guide.size
    law = guide.probabilities
    variation = sum(abs(p-F(1,m)) for p in law.values())/2
    if tv:
        assert variation < F(1,2)
        certificate = {"tv_bound": variation}
    else:
        certificate = {"moment_bound": sum(1/p for p in law.values())/m**2}
    algorithm = ScoredAffineUniform(m, guide.origin, guide.draw, guide.score, **certificate)
    capped = {x: min(p, algorithm.cap) for x,p in law.items()}
    trial_mass = sum(capped.values())
    retained = trial_mass/(m*algorithm.cap)
    candidates = Counter()
    for x, y in product(guide.words, repeat=2):
        z = guide.origin ^ x ^ y
        candidates[z] += capped[x]*capped[y]/trial_mass**2
    assert sum(candidates.values()) == 1
    accepted = {}
    for z, weight in candidates.items():
        failure = sum(capped[y]/trial_mass*max(0, 1-law[guide.origin ^ y ^ z]/algorithm.cap)
                      for y in guide.words)
        assert 1-failure >= algorithm.coin_floor
        beta = algorithm.acceptance_scale
        accept = beta/(1-failure)
        if algorithm.coin_floor >= F(4,5):
            assert failure <= F(1,5) and accept == (1+failure/(1-failure))/2
        else:
            assert failure/(1-beta) <= 1-(algorithm.coin_floor-beta)/(1-beta)
            assert accept == beta + (1-beta)*(failure/(1-beta))*accept
        assert weight*m == (1-failure)/retained
        accepted[z] = weight*accept
    assert set(accepted.values()) == {algorithm.acceptance_scale/(m*retained)}
    return guide, algorithm


def finite_controls(rng):
    pairs = atoms = positive = negative = sparse = 0
    for size in (2, 4, 8, 16, 32):
        for i in range(16):
            if i % 3 == 0:
                weights = [rng.randint(94,106) for _ in range(size)]
            elif i % 3 == 1:
                weights = [rng.randint(1,50)**2 for _ in range(size)]
            else:
                weights = [int(j >= size//2-1) for j in range(size)]
            rng.shuffle(weights)
            guide, _ = finite_law(weights, tv=i%3 == 2)
            for s in range(1,size):
                coefficient = sum(w*(-1)**((j & s).bit_count()) for j,w in enumerate(weights))
                positive += coefficient > 0
                negative += coefficient < 0
            sparse += sum(w == 0 for w in weights)
            pairs += size**2
            atoms += len(guide.words)
    weights = (103,91,98,100,106,101,100,101)
    signs = {sum(w*(-1)**((s & j).bit_count()) for j,w in enumerate(weights)) for s in range(1,8)}
    assert min(signs) < 0 < max(signs)
    return pairs, atoms, positive, negative, sparse


def sampling_controls(rng):
    reports = []
    for weights, tv, count in (((103,91,98,100,106,101,100,101), False, 20),
                               ((1,12,5,32), False, 12), ((0,0,0,1,1,1,1,1), True, 12)):
        guide, algorithm = finite_law(weights, tv=tv)
        draws = Counter(algorithm.draw(rng) for _ in range(count))
        assert draws.keys() <= guide.probabilities.keys() and len(draws) >= 2
        if tv:
            assert any(guide.probabilities[x] == 0 for x in draws)
        reports.append((count, len(draws), guide.calls, guide.scores))
    return reports


def probe_controls():
    comparisons = 0
    for weights, tv in (((103,91,98,100,106,101,100,101),False), ((1,12,5,32),False),
                        ((0,0,0,1,1,1,1,1),True)):
        guide, algorithm = finite_law(weights,tv=tv)
        recorded = []

        def read_probability(p, _rng):
            recorded.append(p)
            return True

        with patch("uniformizing_scored_affine_witness_guides.coin",side_effect=read_probability):
            for probe in guide.words:
                if not guide.probabilities[probe]:
                    continue
                with patch.object(algorithm,"capped_draw",return_value=probe):
                    for z in guide.words:
                        recorded.clear()
                        fired = algorithm.missing_coin(z,None)
                        probability = recorded[0] if fired else 0
                        translate = guide.words[guide.words.index(z) ^ guide.words.index(probe)]
                        assert probability == max(0,1-guide.probabilities[translate]/algorithm.cap)
                        comparisons += 1
    return comparisons


def factory_boundaries():
    checked = 0
    for q, beta, slack in ((F(0),F(1,2),F(1,2)), (F(1,5),F(1,2),F(1,2)),
                           (F(1,2),F(1,5),F(1,4)), (F(3,4),F(1,9),F(1,8))):
        c = 1/(1-beta)
        height = (64*slack.denominator+slack.numerator-1)//slack.numerator
        for _ in range(3):
            ratio = c*q
            assert 0 <= ratio <= 1-slack
            for i in (1, height//2, height-1):
                reach_zero = (ratio**i-ratio**height)/(1-ratio**height)
                gain = 1+slack/2
                assert reach_zero + (1-reach_zero)*(ratio*gain)**height/gain**height == ratio**i
                checked += 1
            assert gain**height >= 33
            c *= gain
            slack /= 2
            height *= 2
    assert F(13*128*33,31) < 1800
    return checked


def many_rare_witnesses(rng):
    records = []
    for h in (1, 4, 12, 42):
        rare = 1 << (3*h)
        size = 1 << (4*h+8)
        origin = 1 << (4*h+9)
        fraction = F(rare,size)
        suppression = F(1,1 << h)
        rare_mass = fraction*suppression
        reverse = fraction/suppression+(1-fraction)**2/(1-rare_mass)
        assert reverse <= F(257,256)
        supplied = 0

        def draw(gen):
            nonlocal supplied
            supplied += 1
            index = gen.randrange(rare) if coin(rare_mass,gen) else gen.randrange(rare,size)
            return origin ^ index

        def score(word):
            index = word ^ origin
            if not 0 <= index < size:
                return F(0)
            return suppression/size if index < rare else (1-rare_mass)/(size-rare)

        algorithm = ScoredAffineUniform(size, origin, draw, score)
        retained = 1-fraction*(1-suppression)
        for b in (1-fraction*(1-suppression**2), 1-2*fraction*(1-suppression)):
            failure = 1-b/retained
            assert b/retained**2 * (1+failure/(1-failure))/2 == 1/(2*retained)
        assert all(0 <= algorithm.draw(rng) ^ origin < size for _ in range(4))
        records.append((h,rare.bit_length()-1,size.bit_length()-1,supplied))
    return records


def switched_sources():
    sites, base, _ = affine_chain(1)
    original = AffineWitnesses(sites,base)
    inputs = [original.offset ^ combination(original.basis,j) for j in range(original.size)]
    literal_rows = configurations = 0
    for cells in (3,4,6,8):
        outside = set()
        endpoint = None
        for switch in range(1 << cells):
            n, rows = tagged_coset_source(sites,base,cells,switch)
            code = AffineWitnesses(n,rows)
            assert code.size == 2*len(inputs)
            mask = sum(1 << (sites+5*i+(switch >> i & 1)) for i in range(cells))
            scores = literal_masks(rows)
            uniform = {}
            common_guide = {}
            for x in inputs:
                common = x | ((x & 1) << (n-1))
                other = common ^ mask ^ (1 << (n-1))
                assert code.contains(common) and code.contains(other)
                assert loss(scores,common) == loss(scores,other) == 0
                assert other not in outside
                outside.add(other)
                literal_rows += 2*len(scores)
                uniform[common] = uniform[other] = F(1,code.size)
                common_guide[common] = F(1,len(inputs))
            if endpoint is None:
                endpoint = common_guide
            assert endpoint == common_guide
            assert sum(abs(p-endpoint.get(x,0)) for x,p in uniform.items()) == 1
            assert max(Counter(abs(v) for row in rows for v in row).values()) <= 16
            configurations += 1
        assert len(outside) == len(inputs)*(1 << cells)
    return configurations, literal_rows


def distance_controls():
    records = []
    for primary in (12,18,24):
        sites, base = partition_source(primary,Random(primary))
        source = AffineWitnesses(sites,base)
        cells = sites
        switch = Random(primary+1).getrandbits(cells)
        n, rows = tagged_coset_source(sites,base,cells,switch)
        lifted = AffineWitnesses(n,rows)
        original_distance = min(combination(source.basis,i).bit_count() for i in range(1,source.size))
        lifted_distance = min(combination(lifted.basis,i).bit_count() for i in range(1,lifted.size))
        assert lifted.size == 2*source.size and lifted_distance >= min(cells,original_distance)
        scopes = {tuple(sorted(map(abs,r))) for r in rows}
        degrees = Counter(v for scope in scopes for v in scope)
        assert len(scopes)*4 == len(rows) and max(degrees.values()) <= 6
        seen = {1}
        while len(seen) < n:
            following = seen | {v for scope in scopes if seen.intersection(scope) for v in scope}
            assert following != seen
            seen = following
        records.append((n,lifted.size,original_distance,lifted_distance,len(rows)))
    return records


def oracle_lower_controls():
    checks = 0
    for cells in (3,4,6):
        size = 1 << cells
        for budget in (0,1,2,4):
            # On the all-negative branch prearrange the probed tags, including a duplicate.
            proposed = [i//2 for i in range(budget)]
            final = len(set(proposed))
            for total in (1,2,5):
                for e in (F(1,100),F(1,4)):
                    discoveries = 0
                    for suite in range(size):
                        found = suite in proposed or suite == final
                        discoveries += 1-(1-e)**total*(not found)
                    assert discoveries/size <= e*total+F(budget+1,size)
                    reverse = (1/e+1/(1-e))/4
                    assert reverse == 1/(4*e*(1-e))
                    checks += 1
    return checks


def native_controls(rng):
    def raw_draw(gen):
        return weighted_index((49,51),gen)

    def raw_score(word):
        return (F(49,100),F(51,100))[word] if word in (0,1) else F(0)

    uniform = ScoredAffineUniform(2,0,raw_draw,raw_score)
    with patch("completing_balanced_physical_witnesses.balanced_orientation_sampler",
               side_effect=lambda maxima, retained, law: (maxima,law)):
        maxima, law = full_sampler_from_scored_guide(1, [], 1, 2, 0, raw_draw, raw_score)
    layout, _ = balanced_physical_layout(1, [], 1)
    root = layout.code.start[3]
    view = SimpleNamespace(code=SimpleNamespace(width=layout.code.width, start=[0,root]))
    readouts = 0
    for _ in range(6):
        label = law.maximum(rng)
        assert maxima.is_maximum(label)
        old = maxima.original_word(label)
        bits = {}
        parity = old
        for i in range(24):
            slot = 24*root+i
            row = layout.ring.row(21*slot*layout.ring.repeats)
            address = layout.code.width+2+slot
            assert row[1] == -address
            bits[address] = rng.getrandbits(1) if i < 23 else parity
            parity ^= bits[address]
        assert named_orientation(view,bits) == bytes((old,))
        readouts += len(bits)
    body, rows = small(2,{})
    @lru_cache(maxsize=2)
    def fixed(label):
        return GrowingParityStage(body.stage,{(0,1):label[0]},copies=2)
    labels = (bytes((0,)),bytes((1,)))
    weights = [fixed(label).exact_count() for label in labels]
    assert max(weights) < 2*min(weights)
    law = UniformMaximumCorrection(1,lambda gen: bytes((uniform.draw(gen),)),lambda x: x in labels,8)
    physical = prepare_physical_draw(law,fixed,body)
    for _ in range(8):
        bits, colors = physical(rng)
        assert set(bits) == {abs(v) for row in rows for v in row}
        assert len(colors) == (body.stage.base.spacer+1)*len(rows)
        assert set(colors) <= {0,1,2} and bytes((bits[4]^bits[9],)) in labels
    # Price a nonmaximal branch, including unequal positive microscopic splits.
    atoms = 0
    for size in (2,4,8,16):
        g = size//2
        w = [F(1+(i%3),2) if i < g else F(1,size**2*(i+1)) for i in range(size)]
        for h in range(g):
            masses = [F(1,2*g)*w[i]/(8*w[h]) if i < g
                      else F(1,2*size*g)*size*w[i]/(8*w[h]) for i in range(size)]
            for i,value in enumerate(masses):
                split = F(1+i%3,5)
                for coin_mass in (split,1-split):
                    assert value*coin_mass/sum(masses) == w[i]*coin_mass/sum(w)
                    atoms += 1
    return maxima.width, readouts, atoms, len(rows), 8


if __name__ == "__main__":
    rng = Random(398720)
    print("ordered pairs, exact output atoms, signed Fourier coefficients and zero-score atoms", finite_controls(rng))
    print("real correction draws, observed words, guide calls and point scores", sampling_controls(rng))
    print("literal translated probe coins under all supported draws", probe_controls())
    print("exact factory exit identities and geometric work bound", factory_boundaries())
    print("many-rare-atom guides: suppression exponent, rare dimension, dimension and calls", many_rare_witnesses(rng))
    print("actual switched source kernels, fully evaluated ordinary rows", switched_sources())
    print("connected bounded-degree tag extensions, witness counts and distances", distance_controls())
    print("hidden-tag search and rare-coset oracle comparisons", oracle_lower_controls())
    print("production maximum width, physical addresses, microscopic masses, miniature rows and draws", native_controls(rng))
