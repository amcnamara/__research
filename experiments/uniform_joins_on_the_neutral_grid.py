"""Uniform feasible grid joins, distinguished edge coordinates, and a buffered physical order."""

from random import SystemRandom

from planar_physical_parity_joins import buffered_repetitions
from sampling_neutral_grid_faces import from_grid_face_clauses, square_grid


def distinguished_edges(rows, columns, *, periodic=False):
    """Map alternate faces to their top edges in the square_grid numbering."""
    if periodic and (rows % 2 or columns % 2):
        raise ValueError("the torus checkerboard construction uses two even side lengths")
    edges, _, _, _ = square_grid(rows, columns, (), periodic=periodic)
    index = {frozenset(edge): i for i, edge in enumerate(edges)}
    height, width = (rows, columns) if periodic else (rows-1, columns-1)
    color = int(periodic)  # The omitted last face of an even torus has color zero.
    return {r*width+c: index[frozenset((r*columns+c, r*columns+(c+1) % columns))]
            for r in range(height) for c in range(width) if (r+c) % 2 == color}


def buffered_grid_order(clauses, spacer, rows, columns, odd, pairs, *, periodic=False):
    """Place existing equality buffers at work repeats and group the marked first rails."""
    path = from_grid_face_clauses(clauses, spacer, 0, rows, columns, odd, pairs, periodic=periodic)
    chosen = distinguished_edges(rows, columns, periodic=periodic)
    stage = path.local.stage
    marked = {g for edge in chosen.values() for g in stage.edge_groups[path.pairs[edge][0]]}
    order, demand = buffered_repetitions(stage.base.groups, stage.base.letters, marked)
    return order, demand


def prepare_uniform_join(path):
    """Grant exact full physical completion after an unweighted feasible orientation draw."""
    def draw(rng=None):
        rng = SystemRandom() if rng is None else rng
        coordinates = rng.getrandbits(len(path.generators))
        word = path.raw_word(coordinates)
        parents, completion = path.fixed(word).prepare_full_sampler()(rng)
        return path.local.body.named_draw(parents, completion)
    return draw
