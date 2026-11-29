"""Literal codes, maximal orientations, edited transport cuts and stopping costs."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import comb
from random import Random
from types import SimpleNamespace

from balanced_native_witnesses_from_seven_windows import balanced_physical_layout
from check_sat_loss_at_five_row_junctions import literal_masks, loss
from check_xor_output_parity_path import small
from completing_balanced_physical_witnesses import BalancedMaxima, GrowingParityStage, affine_chain, named_orientation
from physical_bias_on_sparse_matching_chains import prepare_physical_draw
from retained_witnesses_for_exact_balanced_completion import (
    AffineWitnesses, EditedUniformWitnesses, GuideOrientationLaw, RareWitnessGuide, combination,
    partition_source, path_generators,
)


def cut_optimum(words, radius, guide):
    """Check every nonempty subset of desired outputs against its actual supply neighborhood."""
    size = len(words)
    neighbors = [sum(1 << j for j, y in enumerate(words) if (x^y).bit_count() <= radius) for x in words]
    caps = [0]*(1 << size)
    worst = F(1)
    for chosen in range(1, 1 << size):
        last = chosen & -chosen
        caps[chosen] = caps[chosen^last] | neighbors[last.bit_length()-1]
        mask = caps[chosen]
        star = (mask >> words.index(guide.star)) & 1
        mass = star*guide.rare+(mask.bit_count()-star)*guide.other
        worst = max(worst, F(chosen.bit_count(), size)/mass)
    return worst, len(caps)-1


def path_controls(rng):
    cuts = transitions = row_scores = draws = paired = 0
    for k in range(1, 8):
        sites, source, _ = affine_chain(k)
        gauge = rng.getrandbits(sites)
        clauses = [tuple(-l if (gauge >> (abs(l)-1)) & 1 else l for l in row) for row in source]
        clauses = [tuple(rng.sample(row, 3)) for row in rng.sample(clauses, len(clauses))]
        masks = literal_masks(clauses)
        code = AffineWitnesses(sites, clauses)
        words = [code.offset ^ combination(code.basis, i) for i in range(code.size)]
        assert gauge in words and len(words) == 1 << (k+1)
        for x in range(1 << sites):
            assert code.contains(x) == (loss(masks, x) == 0)
            row_scores += len(clauses)
        for exponent in (0, 1, k+3):
            guide = RareWitnessGuide(code, exponent, gauge)
            logical = sum(F(1, code.size**2)/guide.score(w) for w in words)
            factor = 1 << exponent
            assert logical-1 == F((factor-1)**2, code.size*factor-1)
            deficit = guide.other-guide.rare
            if code.size <= 64:
                convolved = Counter()
                for x, y in product(words, repeat=2):
                    convolved[x^y^guide.star] += guide.score(x)*guide.score(y)
                    paired += 1
                for x in words:
                    assert (deficit*guide.score(x)+convolved[x])/(1+deficit) == F(1, code.size)
                assert code.contains(guide.uniform_by_pair(rng))
            for radius in range(4):
                generators = [v for v in path_generators(k) if v.bit_count() <= radius]
                edited = EditedUniformWitnesses(guide, radius, generators)
                if k >= 3:
                    assert edited.order == (1, 1, 4, code.size)[radius]
                received = Counter()
                for w in words:
                    outcomes = edited.transitions(w)
                    assert sum(p for _, p in outcomes) == 1
                    for dest, p in outcomes:
                        assert 0 <= p <= 1
                        if dest is not None:
                            assert code.contains(dest) and (w^dest).bit_count() <= radius
                            received[dest] += guide.score(w)*p
                        transitions += 1
                assert set(received) == set(words)
                assert set(received.values()) == {1/(code.size*edited.trials)}
                if code.size <= 8:
                    best, tests = cut_optimum(words, radius, guide)
                    assert best == edited.trials
                    cuts += tests
                for _ in range(3):
                    assert edited.draw(rng) in received
                    draws += 1
    return row_scores, cuts, transitions, draws, paired


def partition_controls():
    records = []
    for primary in (12, 18, 24):
        sites, clauses = partition_source(primary, Random(primary))
        code = AffineWitnesses(sites, clauses)
        assert sites == 7*primary//2-1 and len(clauses) == 12*primary-4
        scopes = {tuple(sorted(map(abs, row))) for row in clauses}
        assert 4*len(scopes) == len(clauses)
        degrees = Counter(v for scope in scopes for v in scope)
        assert max(degrees.values()) <= 5
        seen = {1}
        while True:
            following = seen | {v for scope in scopes if not seen.isdisjoint(scope) for v in scope}
            if following == seen:
                break
            seen = following
        assert len(seen) == sites
        masks = literal_masks(clauses)
        projected, minimum = set(), sites
        for index in range(code.size):
            w = combination(code.basis, index)
            assert loss(masks, w) == 0
            projected.add(w & ((1 << primary)-1))
            if w:
                minimum = min(minimum, w.bit_count())
        assert len(projected) == code.size >= 1 << (primary//2)
        radius = minimum-1
        guide = RareWitnessGuide(code, len(code.basis)//2)
        fair = F(sum(comb(sites, j) for j in range(radius+1)), 1 << sites)
        assert fair < guide.rare
        records.append((primary, sites, code.size, minimum, int(1/(guide.rare*code.size))))
    # The union bound for small primary supports has base < 1/2. Use e < 11/4 and square.
    z = F(1, 4096)
    assert F(11, 4)**2 * 125*z/(1-z)**3 < F(1, 4)
    return records


def native_atom_controls():
    """Sum entire finite labels and microscopic splits, including off-code nonmaximal reports."""
    atoms = raw_tests = transport_tests = 0
    for k in (1, 2, 3):
        sites, rows, _ = affine_chain(k)
        code = AffineWitnesses(sites, rows)
        delta, nu = F(1, 1 << (12*sites)), F(1, 1 << sites)
        width = 1 << (sites+2)
        osc = F(101, 100)
        for exponent in (1, k+1):
            guide = RareWitnessGuide(code, exponent)
            weights = {}
            for x, label in product(range(1 << sites), range(4)):
                if code.contains(x) and label < 2:
                    w = 1+F((x+label) % 5, 400)
                else:
                    w = delta * F(1+(x+2*label) % 3, 4*width)
                weights[x, label] = w
            z = sum(weights.values())
            raw = Counter()
            full_c = F(0)
            for (x, label), w in weights.items():
                p = w/z
                q = nu/width
                if label < 2:
                    q += (1-nu)*guide.score(x)/2
                split = F(1+(x+label) % 5, 7)
                raw[x] += p
                for conditional in (split, 1-split):
                    full_c += (p*conditional)**2/(q*conditional)
                    atoms += 1
            logical = 1+(F(1, code.size)-guide.rare)**2/(guide.rare*(1-guide.rare))
            assert 1 <= full_c <= osc**2*logical/(1-nu)+width*delta**2/nu
            for radius in range(4):
                moves = [v for v in path_generators(k) if v.bit_count() <= radius]
                edited = EditedUniformWitnesses(guide, radius, moves)
                coset = [x for x in raw if edited.coordinates(x^guide.star) is not None]
                assert len(coset) == edited.order
                mass = sum(raw[x] for x in coset)
                assert F(edited.order, code.size)/(osc+delta/(2*code.size)) <= mass
                assert mass <= osc*F(edited.order, code.size)+delta/(2*code.size)
                fair = F(sum(any((x^w).bit_count() <= radius for w in coset) for x in raw), 1 << sites)
                lower = mass/max(fair, edited.mass)
                # Price the exact full correction by retaining the fair raw report as well.
                sub = {x: nu/(1 << sites)+(F(1-nu, code.size)/edited.trials if code.contains(x) else 0)
                       for x in raw}
                cap = max(raw[x]/sub[x] for x in raw)
                assert lower <= cap
                assert cap <= max((osc+delta/2)*edited.trials/(1-nu), (1 << sites)*delta/(2*code.size*nu))
                for x in raw:
                    assert 0 < raw[x]/(cap*sub[x]) <= 1
                    assert sub[x]*raw[x]/(cap*sub[x]) == raw[x]/cap
                    raw_tests += 1
                # Choose the next source from previously seen raw values and stop on the first hit.
                active = {0: F(1)}
                hits = work = F(0)
                for step in range(4):
                    following = Counter()
                    for flag, prob in active.items():
                        use_guide = (flag+step) % 3 != 0
                        work += prob
                        for x in raw:
                            atom = prob*(guide.score(x) if use_guide else F(1, 1 << sites))
                            if any((x^w).bit_count() <= radius for w in coset):
                                hits += atom
                            else:
                                following[x.bit_count() % 3] += atom
                            transport_tests += 1
                    active = following
                assert hits+sum(active.values()) == 1 and hits <= work*max(fair, edited.mass)
    return atoms, raw_tests, transport_tests


def actual_balanced_readouts(rng):
    # Existing one-site compiler is large enough to contain 131,042 named cycle orientations.
    maxima = BalancedMaxima(1, [])
    layout, _ = balanced_physical_layout(1, [], 1)
    code = AffineWitnesses(1, [])
    guide = RareWitnessGuide(code, 2)
    repair = EditedUniformWitnesses(guide, 1, (1,))
    assert repair.trials == 1
    labels = rows = names = 0
    site = layout.code.start[3]
    view = SimpleNamespace(code=SimpleNamespace(width=layout.code.width, start=[0, site]))
    for x in [0, 1]+[repair.draw(rng) for _ in range(6)]:
        full_orientation = maxima.draw(x, rng)
        assert maxima.is_maximum(full_orientation) and maxima.original_word(full_orientation) == x
        labels += 1
        rows += maxima.m
        bits = {}
        parity = x
        for j in range(24):
            output = 24*site+j
            row = layout.ring.row(21*output*layout.ring.repeats)
            addr = layout.code.width+2+output
            assert row[1] == -addr
            b = rng.getrandbits(1) if j < 23 else parity
            bits[addr] = b
            parity ^= b
            names += 1
        assert named_orientation(view, bits) == bytes((x,))
    return len(full_orientation), labels, rows, names


def proposal_draws():
    class BranchRandom(Random):
        def __init__(self, seed, fair):
            super().__init__(seed)
            self.first = True
            self.fair = fair

        def getrandbits(self, k):
            if self.first:
                self.first = False
                assert k == 4
                return int(not self.fair)
            return super().getrandbits(k)

    endpoints = []
    body, rows = small(2, {})

    @lru_cache(maxsize=2)
    def stage(word):
        return GrowingParityStage(body.stage, {(0, 1): word[0]}, copies=2)

    def fixed(word):
        endpoints.append(word[0])
        return stage(word)

    maxima = SimpleNamespace(m=4, width=1, draw=lambda word, rng: bytes((word,)))
    guide = RareWitnessGuide(AffineWitnesses(1, []), 2)
    sample = prepare_physical_draw(GuideOrientationLaw(maxima, guide), fixed, body)
    for seed in range(16):
        bits, colors = sample(BranchRandom(85901+seed, seed % 2 == 0))
        assert set(bits) == {abs(l) for row in rows for l in row}
        assert len(colors) == (body.stage.base.spacer+1)*len(rows) and set(colors) <= {0, 1, 2}
        assert endpoints[-1] == bits[4]^bits[9]
    assert set(endpoints) == {0, 1}
    return len(endpoints)


def large_prices():
    results = []
    for k in (5, 11, 21, 41, 95):
        sites, rows, _ = affine_chain(k)
        code = AffineWitnesses(sites, rows)
        exponent = (k+1)//2
        guide = RareWitnessGuide(code, exponent)
        square = 1+F(((1 << exponent)-1)**2, (code.size << exponent)-1)
        price = []
        for r in range(4):
            moves = [v for v in path_generators(k) if v.bit_count() <= r]
            edit = EditedUniformWitnesses(guide, r, moves)
            if k >= 11:
                fair = F(edit.order*sum(comb(sites, j) for j in range(r+1)), 1 << sites)
                assert fair <= edit.mass
            price.append(float(edit.trials))
        results.append((k, float(square-1), price))
    return results


if __name__ == "__main__":
    generator = Random(32865)
    print("literal row scores, exhaustive target cuts, edit transitions, corrected draws, pair combinations", path_controls(generator))
    print("connected partition fixtures (primaries, raw names, witnesses, distance, retained cost)", partition_controls())
    print("microscopic atoms, corrected raw masses, stopped-source transitions", native_atom_controls())
    print("actual orientation width, maxima, program rows, signed output addresses", actual_balanced_readouts(generator))
    print("full miniature conditional draws from both guide proposal branches", proposal_draws())
    print("path size, logical excess cost, expected draws at 0 through 3 edits", large_prices())
