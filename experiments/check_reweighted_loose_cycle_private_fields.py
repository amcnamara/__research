"""Compare the reweighted private law and normalizer to finite sums on literal inputs."""

from fractions import Fraction as F
from functools import reduce
from itertools import product
from random import Random

from check_translated_faces_on_a_loose_cycle import printed, signed_rows
from microscopic_output_from_signed_row_queries import anchor_flip, native_packet, private_fields
from reweighting_loose_cycle_private_fields import distribution_product, open_block, restricted_fields
from signed_row_covers_on_a_loose_clause_cycle import add, amplitude_squares, eye, mul, trace, zeros
from tilted_face_covers_on_a_loose_cycle import field_matrices, open_cost, open_counts
from translated_faces_on_a_loose_cycle import ExactRowEmulator, LooseFaceSampler, ProjectedFace, forced_sites


def labels(forced):
    return tuple(sorted(open_counts(forced[i:i+4]) + (0,)*(4-len(forced[i:i+4]))
                        for i in range(0, len(forced), 4)))


def normalizer_checks(sampler):
    source = sampler.source
    ordinary = tilted = F(0)
    by_signature = {}
    atoms = 0
    for forced in product(range(4), repeat=sampler.n):
        signature = labels(forced)
        counts = distribution_product(signature)
        open_return = F(sum(counts[:sampler.cap+1]), sum(counts))
        face = ProjectedFace(forced, sampler.cap)
        assert face.return_probability >= open_return > 0
        matrices = [field_matrices(sampler.decorated, t)[h] for t, h in zip(sampler.twists, forced)]
        mass = trace(reduce(mul, matrices))
        ordinary += mass
        tilted += mass/open_return
        by_signature[signature] = by_signature.get(signature, 0) + mass
        atoms += 1
    assert all(trace(matrix) == by_signature[key] for key, matrix in source.suffix[0].items())
    assert sum(source.weights) == tilted
    assert source.domination == tilted/ordinary
    return atoms


def local_checks(decorated):
    packet = native_packet(decorated)
    answers = 0
    for twist, previous, outgoing, h in product(range(2), range(3), range(3), range(4)):
        literal = {}
        for z, weights in enumerate(packet.weights):
            u, v, w = d = private_fields(z, decorated)
            e, f = (u, previous) if twist else (u+previous, 0)
            if v == outgoing and int(e != f)+2*int(w != 0) == h:
                multiplier = sum(amplitude_squares(4, e, f))*sum(amplitude_squares(2, w, 0))
                literal[d] = literal.get(d, 0) + weights[7]*multiplier
        table = restricted_fields(decorated, twist, previous, outgoing, h)
        if literal:
            options, weights = table
            assert set(options) == set(literal)
            assert all(w*sum(literal.values()) == literal[d]*sum(weights) for d, w in zip(options, weights))
        else:
            assert table == ()
        answers += 1
    return answers


def grid_checks(source, n):
    tested = 0
    z_values = [F(1), F(n, n+1)**n, F(n, n+1)**(2*n*(n+1))]
    for z in z_values:
        costs = [eye(3)]
        for block in source.blocks:
            local = [zeros(3) for _ in range(len(block)+1)]
            for label, matrix in open_block(source.decorated, block)[0].items():
                norm = sum(c*z**i for i, c in enumerate(label))
                for cost in range(len(local)):
                    local[cost] = add(local[cost], [[x*label[cost]/norm for x in row] for row in matrix])
            following = [zeros(3) for _ in range(len(costs)+len(local)-1)]
            for i, before in enumerate(costs):
                for j, step in enumerate(local):
                    following[i+j] = add(following[i+j], mul(before, step))
            costs = following
        direct = 0
        for signature, matrix in source.suffix[0].items():
            counts = distribution_product(signature)
            direct += trace(matrix)*sum(counts[source.cap+1:])/sum(c*z**i for i, c in enumerate(counts))
        assert sum(trace(matrix) for matrix in costs[source.cap+1:]) == direct
        tested += 1
    if n == 3:
        for label in source.suffix[0]:
            counts = distribution_product(label)
            kept = sum(counts[:source.cap+1])
            total = sum(counts)
            values = [F(n, n+1)**j for j in range(2*n*(n+1)+1)]
            reserve = sum(z**source.cap*total/sum(c*z**i for i, c in enumerate(counts)) for z in values)
            assert 1+3*(n+1)*F(total-kept, total)*reserve >= F(total, kept)
            tested += 1
    return tested


def full_checks(decorated, rng):
    checks = draws = grids = 0
    for n in (3, 5, 8):
        reference = tuple(rng.randrange(8) for _ in range(n))
        switch = rng.randrange(1 << (2*n))
        cap = max(1, n//3)
        sampler = LooseFaceSampler(reference, decorated, cap, reweight_private=True)
        if n <= 5:
            checks += normalizer_checks(sampler)
            grids += grid_checks(sampler.source, n)
        actual = signed_rows(reference, switch)
        anchor, last, _ = printed(actual, decorated)
        for _ in range(3):
            backend = ExactRowEmulator(actual)
            word = sampler.draw(backend, rng)
            assert word < 1 << last and backend.calls == cap
            width = 10+3*int(decorated)
            root = word >> (anchor-1) & 1
            filling = tuple((word >> (anchor+i*width) & ((1 << width)-1))
                            ^ (anchor_flip(decorated) if root else 0) for i in range(n))
            forced = forced_sites(filling, sampler.twists, decorated)
            choices = [[m for m in range(4) if m & h == m] for h in forced]
            hits = total = 0
            for marks in product(*choices):
                total += 1
                hits += sum(open_cost(marks[i:i+4]) for i in range(0, n, 4)) <= cap
            coefficients = distribution_product(labels(forced))
            assert F(hits, total) == F(sum(coefficients[:cap+1]), sum(coefficients))
            assert ProjectedFace(forced, cap).return_probability >= F(hits, total)
            draws += 1
    return checks, draws, grids


if __name__ == "__main__":
    rng = Random(912)
    for decorated in (False, True):
        print("decorated, literal field transitions, cyclic normalizer terms, full draws, grid tests",
              decorated, local_checks(decorated), full_checks(decorated, rng), flush=True)
