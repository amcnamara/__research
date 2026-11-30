"""Independent full-word checks on a connected packet with an incomplete cyclic schedule."""

from itertools import product
from random import Random

from check_sat_loss_at_five_row_junctions import print_native
from connected_five_clause_folded_sat_fixture import numbered_rows, path_inventory
from exterior_pair_waves_before_pivot_repair import role_rows
from gaussian_witnesses_on_signed_ordinary_triples import lift_named_word, loss
from high_girth_tables_for_balanced_pivot_sources import optimal_word
from recovering_signed_five_row_paths import recover_printed_junctions


def component_bound(left, right, edges):
    """Largest combined optimized loss of one sign-complemented frame pair at zero marks."""
    blocks = [{i} for i in range(left + right)]
    for i, j in edges:
        a = next(block for block in blocks if i in block)
        b = next(block for block in blocks if left + j in block)
        if a is not b:
            blocks.remove(b)
            a.update(b)
    attainable = {(0, 0)}
    for block in blocks:
        lcount = sum(i < left for i in block)
        rcount = len(block) - lcount
        attainable = ({(a+lcount, b) for a, b in attainable} |
                      {(a, b+rcount) for a, b in attainable})
    return max(min(a, b) for a, b in attainable)


def exhaustive_bounds():
    graphs = cases = 0
    for lcount, rcount in ((2, 2), (2, 3)):
        addresses = list(product(range(lcount), range(rcount)))
        for mask in range(1 << len(addresses)):
            edges = [edge for i, edge in enumerate(addresses) if mask >> i & 1]
            best = 0
            # Each pair of signed exterior literals is opposed (-1), both false, or both true.
            for values in product((-1, 0, 1), repeat=lcount+rcount):
                left, right = values[:lcount], values[lcount:]
                cases += 1
                if all((left[i] == -1) != (right[j] == -1) for i, j in edges):
                    best = max(best, sum(min(left.count(t), right.count(t)) for t in (0, 1)))
            assert best == component_bound(lcount, rcount, edges)
            graphs += 1
    return graphs, cases


def parsed_control(printed, expected_format):
    rows, decorated, mapping = recover_printed_junctions(printed)
    assert decorated == expected_format
    stars = role_rows(rows)
    names = sorted({abs(lit) for star in stars.values() for _, a, b in star for lit in (a, b)})
    assert names == list(range(1, 136))
    equations = []
    for j, star in enumerate(stars.values()):
        left, right = divmod(j % 225, 15)
        pairs = [([row for row in star if (row[0] > 0) == positive][slot])[1:]
                 for positive, slot in ((True, left), (False, right))]
        sites = [lit for pair in pairs for lit in pair]
        equations.append((sum(1 << (abs(lit)-1) for lit in sites),
                          1 ^ (sum(lit < 0 for lit in sites) % 2)))
    basis = {}
    touched = 0
    for mask, value in equations:
        touched |= mask
        while mask:
            pivot = mask.bit_length()-1
            if pivot not in basis:
                basis[pivot] = mask, value
                break
            old_mask, old_value = basis[pivot]
            mask ^= old_mask
            value ^= old_value
        else:
            assert value == 0
    assert (len(equations), len(basis), touched.bit_count()) == (48, 40, 83)
    # Set the free coordinates, then triangularly solve the observed parity checks.
    start = Random(0).getrandbits(len(names))
    for i, (mask, target) in sorted(basis.items()):
        if (start & mask).bit_count() % 2 != target:
            start ^= 1 << i
    edit = 1 << (129-1)
    assert touched & edit == 0
    scores = []
    for exterior in (start, start ^ edit):
        assert all((exterior & mask).bit_count() % 2 == target for mask, target in equations)
        result = []
        for flip in (0, 1):
            bits = {v: ((exterior >> (v-1)) & 1) ^ flip for v in names}
            raw = optimal_word(rows, bits)
            lifted = lift_named_word(rows, raw, decorated)
            word = {abs(site): lifted[i] ^ (site < 0) for i, site in mapping.items()}
            assert set(word) == {abs(lit) for row in printed for lit in row}
            native = sum(all(word[abs(lit)] == (lit < 0) for lit in row) for row in printed)
            assert native == loss(rows, raw)
            result.append(native)
        scores.append(tuple(result))
    assert scores == [(136, 136), (116, 116)]
    return len(printed), scores


if __name__ == '__main__':
    print('Sharp incomplete-address prices (graphs, signed pair configurations)', exhaustive_bounds())
    rows = numbered_rows(path_inventory(2, 3, seed=7411), 4)
    for decorated in (False, True):
        _, _, blocks = print_native(rows, decorated)
        printed = [row for block in blocks for row in block]
        Random(2607).shuffle(printed)
        print('Zero marked loss, cutoff 135', parsed_control(printed, decorated))
