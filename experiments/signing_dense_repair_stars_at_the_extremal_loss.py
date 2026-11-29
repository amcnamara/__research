"""Explicit extremal signs for ternary clauses with a designated shore of repair sites."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import isqrt
from random import Random

import networkx as nx

from check_independent_repairs_of_mixed_clause_grams import binomial_minimum
from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import literal_score, transformed
from cyclic_quotient_descent import irreducible
from fourier_moments_on_canonical_xor_trees import fwht
from gaussian_witnesses_on_signed_ordinary_triples import lift_named_word
from witness_pencils import gf_mul


def local_scopes(width, degree):
    """Return (first site, second site, pivot, negative pivot literal) for one pair of groups."""
    if width not in (4, 32) or not 1 <= degree <= width:
        raise ValueError("supported local widths are 4 and 32")
    modulus = width | (3 if width == 4 else 5)
    return [(x, slot ^ gf_mul(x, 2, modulus), x ^ slot ^ gf_mul(x, 2, modulus),
             slot < degree // 2) for x in range(width) for slot in range(degree)]


def field_gauge(i, j, dimension, field_bits):
    """Inner product of two packed vectors of field elements."""
    if field_bits not in (8, 64) or dimension < 1:
        raise ValueError("expected a positive dimension and an 8- or 64-bit field")
    if not (0 <= i < 1 << (field_bits * dimension) and
            0 <= j < 1 << (field_bits * dimension)):
        raise ValueError("group label does not fit the field vector")
    order = 1 << field_bits
    modulus = order | 27
    mask = order - 1
    total = 0
    for _ in range(dimension):
        total ^= gf_mul(i & mask, j & mask, modulus)
        i >>= field_bits
        j >>= field_bits
    return total


def bit(word, index):
    return (word >> index) & 1


def indexed_rows(i, j, groups, width, scopes, gauge):
    """Emit one macrocell of signed clauses in the global variable numbering."""
    for x, y, z, negative in scopes:
        a = 1 + i * width + x
        b = 1 + (groups + j) * width + y
        pivot = 1 + (2 * groups + i * groups + j) * width + z
        yield (-a if bit(gauge, x) else a, -b if bit(gauge, width + y) else b,
               -pivot if negative else pivot)


def cell_cost(scopes, width, exterior):
    """Minimum over all private pivots at a fixed pair of exterior words."""
    demands = [[0, 0] for _ in range(width)]
    for x, y, z, negative in scopes:
        if not bit(exterior, x) and not bit(exterior, width + y):
            demands[z][negative] += 1
    return sum(min(counts) for counts in demands)


def flat_controls():
    evaluations = 0
    for degree in (2, 3, 4):
        size = 4 ** degree
        rows = []
        for gauge in range(size):
            pivot = 2 * degree + 1 + gauge
            for index in range(degree):
                a, b = 2 * index + 1, 2 * index + 2
                rows.append((-a if bit(gauge, a-1) else a, -b if bit(gauge, b-1) else b,
                             -pivot if index < degree // 2 else pivot))
        assert len(set(tuple(map(abs, row)) for row in rows)) == len(rows)
        expected = size * binomial_minimum(degree // 2, (degree + 1) // 2)
        for exterior in range(size):
            charges = Counter()
            for a, b, pivot in rows:
                if bit(exterior, abs(a)-1) == (a < 0) and bit(exterior, abs(b)-1) == (b < 0):
                    charges[pivot] += 1
            assert sum(min(charges[site], charges[-site])
                       for site in range(2*degree+1, 2*degree+1+size)) == expected
            evaluations += len(rows)
    return evaluations


def cell_controls():
    width = 4
    field_order = 1 << (2 * width)
    tables = {}
    words = 0
    for degree in (3, 4):
        scopes = local_scopes(width, degree)
        rows = list(indexed_rows(0, 0, 1, width, scopes, 0))
        costs = []
        for exterior in range(field_order):
            literal = []
            for pivots in range(1 << width):
                word = exterior | (pivots << (2 * width))
                literal.append(literal_score(rows, {v: bit(word, v-1) for v in range(1, 3*width+1)}))
                words += 1
            costs.append(min(literal))
            assert costs[-1] == cell_cost(scopes, width, exterior)
        spectrum = fwht(costs)
        assert spectrum[0] == field_order * width * binomial_minimum(degree//2, (degree+1)//2)
        assert fwht(spectrum) == [v * field_order for v in costs]
        assert sum(v*v for v in spectrum) == field_order * sum(v*v for v in costs)
        tables[degree] = costs, spectrum
    return tables, words


def spectral_controls(tables, rng):
    width, order = 4, 256
    table = [[field_gauge(i, j, 1, 8) for j in range(order)] for i in range(order)]
    for difference in range(1, order):
        assert sorted(table[difference]) == list(range(order))
    characters = [fwht([int(x == v) for x in range(order)]) for v in range(order)]
    for char in range(1, order):
        i, k = rng.sample(range(order), 2)
        assert sum(characters[char][table[i][j]] * characters[char][table[k][j]]
                   for j in range(order)) == 0
    cell_counts = 0
    bounds = []
    for degree, (costs, spectrum) in tables.items():
        mask = (1 << width) - 1
        pure = [j for j in range(1, order) if j <= mask or not (j & mask)]
        pure_mass = sum(abs(spectrum[j]) for j in pure)
        mixed_mass = sum(map(abs, spectrum[1:])) - pure_mass
        denominator = order * width * degree
        mean = Fraction(spectrum[0], denominator)
        radius = (Fraction(pure_mass, order) + Fraction(mixed_mass, isqrt(order))) / denominator
        assert radius < mean
        bounds.append((mean, radius))
        for trial in range(4):
            left = [rng.randrange(1<<width) if trial else i % (1<<width) for i in range(order)]
            right = [rng.randrange(1<<width) if trial else i >> width for i in range(order)]
            histogram = Counter(table[i][j] ^ left[i] ^ (right[j] << width)
                                for i, j in product(range(order), repeat=2))
            actual = sum(n * costs[word] for word, n in histogram.items())
            transformed = fwht([histogram[word] for word in range(order)])
            assert actual * order == sum(a*b for a, b in zip(spectrum, transformed))
            assert max(map(abs, transformed[1:])) <= order * isqrt(order)
            assert max(abs(transformed[j]) for j in pure) <= order
            assert abs(Fraction(actual, order**2 * width * degree) - mean) <= radius
            cell_counts += order**2
    return cell_counts, bounds


def joins_and_native_controls(rng):
    width, groups = 4, 3
    scopes = local_scopes(width, 3)
    rows = [row for i, j in product(range(groups), repeat=2)
            for row in indexed_rows(i, j, groups, width, scopes, field_gauge(i,j,1,8))]
    graph = nx.Graph()
    pairs = Counter()
    for row in rows:
        for pair in combinations(sorted(map(abs, row)), 2):
            pairs[pair] += 1
            graph.add_edge(*pair)
    assert max(pairs.values()) == 1
    terminals = (1, 2, 3)
    assert nx.is_connected(graph.subgraph(set(graph) - set(terminals)))
    base = nx.complete_graph(4)
    names = {(i, v):(i, v) for i in base for v in graph}
    for i, j in base.edges:
        end_i = terminals[sorted(base[i]).index(j)]
        end_j = terminals[sorted(base[j]).index(i)]
        names[j, end_j] = names[i, end_i]
    joined = [[names[i, abs(v)] for v in row] for i in base for row in rows]
    joined_pairs = Counter(tuple(sorted(p)) for row in joined for p in combinations(row,2))
    assert max(joined_pairs.values()) == 1
    per_site = Counter(v for row in joined for v in row)
    assert max(per_site.values()) == 2 * groups * 3
    native = 0
    for planted in (False, True):
        source = [(abs(a) if planted else a,b,p) for a,b,p in rows]
        for _ in range(3):
            raw = {v: rng.randrange(2) for v in graph}
            if planted:
                raw.update({v:1 for v in range(1,groups*width+1)})
            for site in range(2*groups*width+1, max(graph)+1):
                incident = [row for row in source if abs(row[2]) == site]
                raw[site] = min((0, 1), key=lambda b: literal_score(incident,{**raw,site:b}))
            expected = literal_score(source, raw)
            if planted:
                assert expected == 0
            else:
                model = 0
                for i,j in product(range(groups),repeat=2):
                    exterior = sum(raw[1+i*width+x] << x for x in range(width))
                    exterior |= sum(raw[1+(groups+j)*width+y] << (width+y) for y in range(width))
                    model += cell_cost(scopes,width,exterior ^ field_gauge(i,j,1,8))
                assert model == expected
            for decorated in (False, True):
                blocks = print_native(source,decorated)[2]
                native_rows, mapping = transformed([row for block in blocks for row in block],rng)
                full = lift_named_word(source,raw,decorated)
                actual = {abs(image):full[v] ^ (image < 0) for v,image in mapping.items()}
                assert literal_score(native_rows,actual) == expected
                native += len(native_rows)
    return len(joined_pairs), native


def large_controls(rng):
    width, degree, groups = 32, 30, 1 << 128
    scopes = local_scopes(width, degree)
    assert irreducible((1<<64) | 27) and irreducible((1<<8) | 27)
    by_pivot = [[(x,y,neg) for x,y,z,neg in scopes if z == v] for v in range(width)]
    for support in by_pivot:
        assert len({x for x,_,_ in support}) == len({y for _,y,_ in support}) == degree
        assert sum(neg for _,_,neg in support) == degree//2
    total = 0
    for _ in range(24):
        i, j, other = (rng.getrandbits(128) for _ in range(3))
        gauge = field_gauge(i,j,2,64)
        assert gauge ^ field_gauge(i,other,2,64) == field_gauge(i,j^other,2,64)
        rows = list(indexed_rows(i,j,groups,width,scopes,gauge))
        for (x,y,z,negative),(a,b,p) in zip(scopes,rows):
            assert abs(a) == 1+i*width+x and abs(b) == 1+(groups+j)*width+y
            assert abs(p) == 1+(2*groups+i*groups+j)*width+z and (p<0) == negative
            assert ((a<0) | ((b<0)<<1)) == (bit(gauge,x) | (bit(gauge,width+y)<<1))
            total += 1
    price = binomial_minimum(15,15)/30
    margin = price - Fraction(3,32)*(1+Fraction(2,30*64))
    assert margin == Fraction(81212724873017,1441151880758558720) > Fraction(1,1<<32)
    assert Fraction(1 << width, isqrt(groups)) == Fraction(1,1<<32)
    return total, price, margin


def main():
    rng = Random(202611290643)
    print("Exact reused-pair star row evaluations", flat_controls())
    tables, words = cell_controls()
    print("Complete local source assignments", words)
    cases,bounds = spectral_controls(tables,rng)
    print("Field-signed cells scored", cases, "mean and certified radius", bounds)
    print("Joined distinct pairs and complete native rows", joins_and_native_controls(rng))
    print("Indexed degree-30 rows, extremal density and mixed slack", large_controls(rng))


if __name__ == "__main__":
    main()
