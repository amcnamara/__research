"""Products on the ordinary face coordinates of a physically marked neutral grid."""

from fractions import Fraction
from random import SystemRandom

from omitted_cycle_rank import weighted_index
from passive_packet_perfect_sample import coin
from uniform_joins_on_the_neutral_grid import distinguished_edges


def interior_face_pairs(rows, columns, *, periodic=False):
    """List the two retained face bits incident to each interior marked rail."""
    chosen = distinguished_edges(rows, columns, periodic=periodic)
    height, width = (rows, columns) if periodic else (rows-1, columns-1)
    retained = height*width-int(periodic)
    pairs = []
    for below, edge in chosen.items():
        row, col = divmod(below, width)
        if row == 0 and not periodic:
            continue
        above = ((row-1) % height)*width+col
        if above < retained and below < retained:
            pairs.append((above, below, edge))
    return tuple(pairs)


def prepare_face_product_mixture(path, components):
    """Draw a rational mixture of face products, then the exact physical completion.

    A component is a nonnegative mixing weight and a sequence of probabilities of
    one in the FacePath generator order, including any winding coordinates.
    """
    weights, biases = [], []
    for weight, probabilities in components:
        weight = Fraction(weight)
        probabilities = tuple(map(Fraction, probabilities))
        if weight < 0 or len(probabilities) != len(path.generators):
            raise ValueError("invalid mixture weight or number of face coordinates")
        if any(p < 0 or p > 1 for p in probabilities):
            raise ValueError("face probabilities must be between zero and one")
        if weight:
            weights.append(weight)
            biases.append(probabilities)
    if not weights:
        raise ValueError("the mixture must have positive total weight")

    def draw(rng=None):
        rng = SystemRandom() if rng is None else rng
        probabilities = biases[weighted_index(weights, rng)]
        coordinates = sum(1 << j for j, p in enumerate(probabilities) if coin(p, rng))
        stage = path.fixed(path.raw_word(coordinates))
        parents, letters = stage.prepare_full_sampler()(rng)
        return path.local.body.named_draw(parents, letters)

    return draw
