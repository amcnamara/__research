"""An exact heat bath on two permitted second-center words of one physical ring."""

from itertools import combinations
from random import SystemRandom

from dispersed_incidence_blocks import decode_incidence_blocks
from known_parent_xor_gas import BITS, chart_selector


PAIRS = tuple(combinations(range(4), 2))


def four_chart_choice(gases, prefactors):
    """Couple four chart labels from the past with exact pair heat baths."""
    races = [chart_selector((gases[i], gases[j]), (prefactors[i], prefactors[j])) for i, j in PAIRS]

    def choose(rng):
        image = list(range(4))
        while len(set(image)) > 1:
            k = rng.randrange(len(PAIRS))
            left, right = PAIRS[k]
            winner = PAIRS[k][races[k](rng)]
            # Prepend this older map. Both labels now lead to the winner's
            # previous image, and labels outside this pair are unchanged.
            image[left] = image[right] = image[winner]
        return image[0]
    return choose


def prepare_center_pair_heat_bath(clauses, raw_pins, first_centers, second_centers, free_blocks,
                                  spacer, demand_after, demand_step=None):
    """Prepare draw(rng) on the union of two center words with their common raw pins.

    The two words name the same center sites. Each component is an instance
    of the dispersed incidence block conditional at the original strengths.
    The returned sample contains the named Boolean assignment and all cyclic colors.
    """
    rows = tuple(map(tuple, clauses))
    blocks = tuple(map(tuple, free_blocks))
    pins = dict(raw_pins)
    words = (dict(first_centers), dict(second_centers))
    if words[0].keys() != words[1].keys() or words[0] == words[1]:
        raise ValueError("supply two distinct words on the same center identifiers")
    if pins.keys() & words[0].keys():
        raise ValueError("supply common raw pins separately from the two center words")
    models = [decode_incidence_blocks(rows, pins | word, blocks, spacer, demand_after, demand_step)
              for word in words]
    charts = [(model, b, model.stage.gas(b)) for model in models for b in BITS]
    choose = four_chart_choice([gas for _, _, gas in charts], [m.stage.reference(b) for m, b, _ in charts])

    def draw(rng=None):
        rng = SystemRandom() if rng is None else rng
        while True:
            model, b, gas = charts[choose(rng)]
            labels = model.stage.draw_chart(b, gas, rng)
            if labels is not None:
                break
        raw = model.raw_word(labels)
        microscopic = model.stage.fixed_parents(labels).prepare_sampler()(rng)
        return model.body.named_draw(tuple(raw[v] for v in model.body.parent_ids), microscopic)
    return draw


def check_backward_maps(weights):
    """Verify the harmonic hitting probabilities of all four absorption labels."""
    from itertools import product

    checked = 0
    for image in product(range(4), repeat=4):
        for i, j in PAIRS:
            for q in range(4):
                probability_mass = sum(w for v, w in enumerate(weights) if image[v] == q)
                untouched = sum(w for v, w in enumerate(weights) if v not in (i, j) and image[v] == q)
                pair_mass = weights[i]+weights[j]
                to_i = untouched + pair_mass*(image[i] == q)
                to_j = untouched + pair_mass*(image[j] == q)
                assert weights[i]*to_i+weights[j]*to_j == pair_mass*probability_mass
                checked += 1
    return checked


def check_physical_union():
    from fractions import Fraction
    from itertools import product
    from random import Random

    from check_physical_gate_graph import holds
    from interior_selector_marginal import bridge, mul, private, trace_chain
    from known_parent_xor_gas import chart_factors

    t, x, y, z, p, gate, reward = range(1, 8)
    rows = [(-t, t), (t, -x), (t, -y), (t, -z), (t, -p), (t, -reward), (t,), (-gate, x, y)]
    for tv, zv in product(BITS, repeat=2):
        values = (tv, zv, 1-(tv & (1-zv)))
        rows.append(tuple(-v if bit else v for v, bit in zip((t, z, gate), values)))
    Random(663).shuffle(rows)
    demand = rows.index((t,))
    pins, blocks = {p: 1}, [(z,)]
    words = [{x: k, y: k} for k in BITS]
    weights = [0]*4
    atoms = 0
    for model_index, word in enumerate(words):
        for tv, zv, gv, rv in product(BITS, repeat=4):
            bits = pins | word | {t: tv, z: zv, gate: gv, reward: rv}
            matrices = [mul(private(holds(row, bits), len(row) == 1), bridge(2, int(j == demand)))
                        for j, row in enumerate(rows)]
            numerator = trace_chain(matrices)
            scale = 3**len(rows)
            assert numerator % scale == 0
            weights[2*model_index+tv] += numerator//scale
            atoms += 1
        model = decode_incidence_blocks(rows, pins | word, blocks, 2, demand, 0)
        total = sum(weights[2*model_index:2*model_index+2])
        assert model.count_interval(Fraction(1, 4)) == (total, total)
        for b in BITS:
            stage = model.stage
            gas = stage.gas(b)
            lower = upper = stage.reference(b)*stage.scale
            for _, _, lo, hi in chart_factors(gas, Fraction(1, 16*len(gas.host))):
                lower *= lo
                upper *= hi
            assert lower <= weights[2*model_index+b] <= upper

    draw = prepare_center_pair_heat_bath(rows, pins, *words, blocks, 2, demand, 0)
    rng = Random(7057)
    for _ in range(16):
        bits, colors = draw(rng)
        assert bits[p] == 1 and bits[x] == bits[y] and set(bits) == set(range(1, 8))
        assert all(b in BITS for b in bits.values())
        assert len(colors) == 3*len(rows) and all(c in range(3) for c in colors)
    return weights, atoms, 16


if __name__ == "__main__":
    physical, atoms, draws = check_physical_union()
    identities = sum(check_backward_maps(weights) for weights in (physical, (1, 2, 7, 19),
                                                                  (1 << 80, 1, 9, 11)))
    print(f"{identities:,} exact backward-map identities, {atoms} literal physical masses, "
          f"four chart enclosures, two center-word counts and {draws} complete union draws.")
