"""Two-face conditionals, checkerboard cut laws, and all-free physical controls."""

from dataclasses import replace
from fractions import Fraction as F
from itertools import product
from random import Random

from check_affine_physical_xor_path import scattered
from check_neutral_grid_faces import boundary
from check_physical_parity_block_connectors import decoded
from check_uniform_neutral_grid_join import NativeRailTransfer, orientation, physical_layout
from independent_faces_on_the_neutral_grid import interior_face_pairs, prepare_face_product_mixture
from physical_xor_parent_law import ParentStage
from planar_physical_parity_joins import locality_error
from sampling_neutral_grid_faces import FacePath, square_grid
from uniform_joins_on_the_neutral_grid import distinguished_edges
from xor_output_parity_path import ParityPath, ParityStage


def face_cuts(rng):
    enclosures = flips = seams = 0
    signs = set()
    for rows, cols, periodic in ((2, 3, False), (3, 3, False), (4, 3, False),
                                 (10, 13, False), (4, 6, True), (12, 16, True)):
        height, width = (rows, cols) if periodic else (rows-1, cols-1)
        if rows*cols <= 9:
            charges = [i for i in range(1 << (rows*cols)) if i.bit_count() % 2 == 0]
        else:
            raw = rng.getrandbits(rows*cols)
            charges = [0, raw ^ (raw.bit_count() % 2)]
        pairs = interior_face_pairs(rows, cols, periodic=periodic)
        h = height*width//2-1 if periodic else (height*width+1)//2-(width+1)//2
        assert len(pairs) == h == len({i for a, b, _ in pairs for i in (a, b)})//2
        for row in range(1, height):
            assert sum(a//width == row-1 and b//width == row for a, b, _ in pairs) >= width//2
            seams += 1
        marks = sum(1 << e for e in distinguished_edges(rows, cols, periodic=periodic).values())
        for charge in charges:
            odd = [divmod(i, cols) for i in range(rows*cols) if charge >> i & 1]
            edges, anchor, faces, winding = square_grid(rows, cols, odd, periodic=periodic)
            # The origin of the affine face coordinates may be any particular join.
            anchor ^= orientation(0, faces, rng.getrandbits(len(faces)))
            configurations = range(1 << len(faces)) if rows*cols <= 9 else [rng.getrandbits(len(faces))]
            for labels in configurations:
                word = orientation(anchor, faces, labels)
                assert boundary(edges, word) == charge
                wind = labels >> (len(faces)-winding) << (len(faces)-winding)
                base = orientation(anchor, faces, wind)
                for a, b, edge in pairs:
                    sign = (base >> edge) & 1
                    signs.add(sign)
                    assert (word >> edge) & 1 == sign ^ ((labels >> a) & 1) ^ ((labels >> b) & 1)
                    for j in (a, b):
                        assert faces[j].bit_count() == 4 and faces[j] & marks == 1 << edge
                        assert ((word ^ faces[j]) >> edge) & 1 != (word >> edge) & 1
                        flips += 1
                enclosures += 1
    assert signs == {0, 1}
    return enclosures, flips, seams


def strength_bounds():
    d = F(2, 21325)
    checks = 0
    for a in (200000, 2**24, 10**100):
        j = 5*(20+a.bit_length())
        theta, zeta, error = locality_error(a, j, j)
        minimum_n = (32*d.denominator*theta.denominator).bit_length()
        error += F(4, 1 << minimum_n)
        assert zeta < F(1, 16) and error < d*theta/4
        assert 9*d*theta/4 < F(1, 2)
        for lam in (F(1, 2**96), F(1, 2**140)):
            for p, deriv in ((lam/(1+lam), 1/(1+lam)**2),
                             (2*lam/(1+lam)**2, 2*(1-lam)/(1+lam)**3)):
                t = 1-2*p
                gamma = 96*lam*deriv*t**23/(1-t**48)
                assert F(1, 2) < gamma <= (lam*deriv/p)*t**-24 < 2
                assert d*theta/4 < d*theta*gamma-error
                assert d*theta*gamma+error < F(1, 2)
                checks += 1
    return checks


def pair_tables():
    tested = 0
    for reverse in (False, True):
        for a, b, c, d in product((13, 14), (10, 11), (10, 11), (13, 14)):
            entries = (a, b, c, d) if not reverse else (b, a, d, c)
            w = tuple(x*x for x in entries)
            total = sum(w)
            high, low = ((1, 2), (0, 3)) if reverse else ((0, 3), (1, 2))
            assert all(10*w[i] >= 13*w[j] and w[i] <= 2*w[j] for i in high for j in low)
            assert 9*min(w) >= total
            det = F(abs(entries[0]*entries[3]-entries[1]*entries[2]), total)
            assert det >= F(1, 30)
            for x, y in product(((1, 0, 1), (3, 4, 5), (4, 3, 5), (0, 1, 1)), repeat=2):
                dot = sum(entries[2*i+j]*x[i]*y[j] for i, j in product((0, 1), repeat=2))
                assert F(dot*dot, total*x[2]**2*y[2]**2) <= 1-det*det
                tested += 1
    return tested


def history_dependent_target():
    # Change the favored XOR only between pairs. Keep its sign fixed across histories
    # of the same pair; both its conditional biases can depend on the full history.
    depth = 3
    target = {(0, 0): F(1)}
    for j in range(depth):
        extended = {}
        for (x, y), mass in target.items():
            w = [((13+(x+i+y*j) % 2) if i ^ k == j % 2 else (10+(y+k+x*j) % 2))**2
                 for i, k in product((0, 1), repeat=2)]
            for u, (i, k) in enumerate(product((0, 1), repeat=2)):
                extended[x | (i << j), y | (k << j)] = mass*w[u]/sum(w)
        target = extended
    # Nonproduct laws within each color, including each color's exact marginal.
    words = range(1 << depth)
    left = {x: sum(target[x, y] for y in words) for x in words}
    right = {y: sum(target[x, y] for x in words) for y in words}
    alts = [[1+(x.bit_count() % 2)*k for x in words] for k in (1, 3, 9)]
    laws = [{x: F(w, sum(weights)) for x, w in enumerate(weights)} for weights in alts]
    count = 0
    for q, s in product([left]+laws, [right]+laws):
        moment = sum(p*p/(q[x]*s[y]) for (x, y), p in target.items())
        assert moment >= (1-F(1, 30)**2)**-depth
        count += 1
    return count


def finite_rank_controls():
    # A correlated label and an interfering rank-two pure state on four pairs.
    h = 4
    n = 1 << h
    scalar = F(1, 20**(h//2))
    aff_uniform = aff_quantum = moment_mix = moment_quantum = F(0)
    for x, y in product(range(n), repeat=2):
        amp = scalar*3**(h-(x ^ y).bit_count())
        character = (-1)**((x ^ y).bit_count())
        measured = F(4+3*character, 5*n)
        assert abs(measured) <= F(7, 5*n)
        # A fair shared sign biases the parity on each side while retaining full support.
        qmix = F(1, n*n)*(1+F(character, 4))
        aff_uniform += amp/n
        aff_quantum += amp*abs(measured)
        moment_mix += amp**4/qmix
        moment_quantum += amp**4/measured**2
    cap = F(4, 5)**h
    assert aff_uniform**2 == cap and aff_quantum**2 <= 2*cap
    assert min(moment_mix, moment_quantum) >= 1/(2*cap) > 1
    return n*n, moment_mix, moment_quantum


def free_physical_conditionals():
    rows, cols = 3, 3
    odd = [(0, 0), (0, 2), (2, 0), (2, 2)]
    edges, anchor, faces, _ = square_grid(rows, cols, odd)
    upper, lower, rail = interior_face_pairs(rows, cols)[0]
    marks = {2*e for e in distinguished_edges(rows, cols).values()}
    masses = [0]*(1 << len(faces))
    for selectors in product((0, 1), repeat=2):
        transfer = NativeRailTransfer(selectors)
        for labels in range(len(masses)):
            u = orientation(anchor, faces, labels)
            word = sum(1 << (2*e+1-(u >> e & 1)) for e in range(len(edges)))
            masses[labels] += transfer.mass(word, 2*len(edges), marks)
    others = ((1 << len(faces))-1) ^ (1 << upper) ^ (1 << lower)
    min_excess, max_excess = 1, 0
    tests = 0
    for translate in (0, 1 << lower):
        sign = (orientation(anchor, faces, translate) >> rail) & 1
        for keep in range(1 << len(faces)):
            if keep & ~others:
                continue
            for value in range(1 << len(faces)):
                if value & ~keep:
                    continue
                w = [0]*4
                for labels, mass in enumerate(masses):
                    labels ^= translate
                    if labels & keep == value:
                        pos = 2*((labels >> upper) & 1)+((labels >> lower) & 1)
                        w[pos] += mass
                high, low = ((0, 3), (1, 2)) if sign else ((1, 2), (0, 3))
                assert all(w[j] < w[i] < 2*w[j] for i in high for j in low)
                a, b, c, d = w
                # Pearson chi-square against the product of the exact one-face marginals.
                numerator = (a*d-b*c)**2
                denominator = (a+b)*(c+d)*(a+c)*(b+d)
                assert 960*denominator < 10**30*numerator < 961*denominator
                excess = numerator/denominator
                min_excess, max_excess = min(min_excess, excess), max(max_excess, excess)
                tests += 1
    return len(masses), tests, min_excess, max_excess


def full_draws(rng):
    edges, anchor, faces, _ = square_grid(2, 3, [(0, 0), (1, 2)])
    body, _, _ = scattered(41021, 2*len(edges), signed_edge=None, grouped=True)
    stage = body.stage
    body = replace(body, stage=ParentStage(stage.base, stage.reads, stage.count, {}))
    raw = ParityPath(body, ParityStage(body.stage, {}, 2))
    path = FacePath(raw, [(2*i, 2*i+1) for i in range(len(edges))], anchor, faces)
    assert not body.stage.pins
    controls = [
        ([(1, (0, 1)), (0, (1, 1))], {2}),
        ([(1, (1, 0)), (2, (0, 1))], {1, 2}),
        ([(3, (F(2, 5), F(4, 5)))], {0, 1, 2, 3}),
    ]
    for components, valid in controls:
        draw = prepare_face_product_mixture(path, components)
        bits, colors = draw(rng)
        word, _, _ = decoded(body, raw.stage, bits, colors)
        assert path.coordinates(word) in valid and (len(bits), len(colors)) == (157, 2420)
    return len(controls), len(bits), len(colors)


if __name__ == "__main__":
    rng = Random(18328)
    print("Feasible words, paired face flips and row seams:", face_cuts(rng), flush=True)
    print("Original-strength two-sided odds and local affinity controls:",
          strength_bounds(), pair_tables(), flush=True)
    print("Products of full checkerboard laws and rank-two controls:",
          history_dependent_target(), finite_rank_controls(), flush=True)
    print("Printed rows, groups, marked copies and switched repetitions:", physical_layout(), flush=True)
    print("Free native masses, conditional tables and exact-marginal excess range:",
          free_physical_conditionals(), flush=True)
    print("Completed product draws, named bits and native colors:", full_draws(rng), flush=True)
