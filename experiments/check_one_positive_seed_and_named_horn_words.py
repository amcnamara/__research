"""Check the source parser, exact restricted responses and two numbered native scores."""

from collections import Counter
from fractions import Fraction
from itertools import product
from random import Random

from check_acquired_scopewise_matchings_on_the_signed_sat_ring import check_choices, native_from_selected
from check_anonymous_parent_and_matched_words_on_consistency_rings import disguise
from check_imperfect_native_words_from_recovered_qhorn_charts import physical
from check_original_sat_bits_in_repeated_bank_signatures import torus
from check_signed_ring_loss_on_two_scope_sat_reductions import loss, scopes
from encoding_five_occurrence_sat_in_two_and_three_clause_scopes import encode, literal_row
from joint_projection_clause_forest import horn_word
from native_price_of_one_positive_sat_seed import sparse_price
from one_positive_seed_in_the_signed_sat_ring import (
    acquire_horn_heads, gated_work, heads_for_word, horn_matchings, one_seed_parent, parity_source_word, read_gate,
    read_split, recover_one_seed_affine, three_branch_parent,
)
from projected_clause_labels_on_the_compact_sat_source import tuple_price_enclosure
from reading_variable_consistency_rings_from_signed_sat_clauses import read_ring
from two_preselected_sat_ring_matchings_against_hidden_heads import acquire_binary_pair


def audit_parent(rows):
    monitor = Counter(abs(v) for row in rows for v in row)
    assert len(rows) == len(set(tuple(sorted(row, key=abs)) for row in rows))
    assert all(len(set(map(abs, r))) == 3 for r in rows)
    assert set(monitor.values()) == {5} and sum(all(a > 0 for a in row) for row in rows) == 1
    return len(monitor)


def every_head():
    total = least = 0
    for a, b in product(range(8), repeat=2):
        old = [literal_row((1, 2, 3), h) for h in (a, b)]
        counts = Counter(encode(old).rows)
        layer = read_ring(counts)
        for first, second in product(range(3), repeat=2):
            declared = (first, second)
            pair, short = horn_matchings(layer, counts, declared)
            assert pair[0].isdisjoint(pair[1])
            assert [set(r) for r in short] == [{v for k, v in enumerate(r) if v < 0 or k == j}
                                                for r, j in zip(layer.old, declared)]
            feasible = []
            for bits in product(range(2), repeat=3):
                word = dict(enumerate(bits, 1))
                if not loss(short, word):
                    feasible.append(bits)
                    assert not loss(layer.old, word)
                selected = heads_for_word(layer.old, word)
                literal_only = [tuple(v for i, v in enumerate(row) if v < 0 or i == k)
                                for k, row in zip(selected, layer.old)]
                assert loss(literal_only, word) == loss(layer.old, word)
                total += 1
            got = horn_word(3, short)
            expected = [min(t[j] for t in feasible) for j in range(3)] if feasible else None
            assert got == expected
            least += 1
    return total, least


def cube_masks():
    count = 0
    for mask in range(1, 256):
        rows = [literal_row((1, 2, 3), k) for k in range(8) if mask >> k & 1]*3
        parent = one_seed_parent(rows)
        assert audit_parent(parent) == 6*(7+2*len(rows))
        work, owners, private = read_split(parent)
        gate = read_gate(work)
        assert len(private) == len(owners) == 3*len(gated_work(rows))
        assert len(gate.source) == len(rows)
        # Undo the pre-split renaming on the reconstructed old variables by comparing truth tables.
        meets = sum(not loss(gate.source, dict(zip(sorted({abs(v) for r in gate.source for v in r}), bits)))
                    for bits in product(range(2), repeat=3))
        assert meets == 8-mask.bit_count()
        count += meets
    return 255, count


def parity_rows(variables, rhs):
    return [literal_row(s, h) for s, b in zip(variables, rhs, strict=True)
            for h in range(8) if h.bit_count() % 2 != b]


def mapped_seed(old_parent, received, renaming):
    back = {abs(v): k for k, v in renaming.items()}
    layer = read_ring(Counter(received))
    seeds = {v: k for k, v in enumerate(old_parent[0])}
    addresses = {}
    for row in layer.clauses:
        for a in row:
            i, role = divmod(back[a.z]-1, 4)
            assert role == 2
            before = abs(old_parent[i//3][i % 3])
            if before in seeds:
                assert addresses.setdefault(seeds[before], abs(a.literal)) == abs(a.literal)
    return addresses, layer


def selected_seed_controls():
    variables = [(1, 2, 3), (1, 4, 5), (2, 4, 6), (3, 5, 6)]
    good = parity_rows(variables, (0, 1, 0, 1))
    bad = parity_rows(variables, (1, 1, 0, 1))
    reference = None
    result = []
    for good_slot in (0, 1, 2):
        parent = three_branch_parent(tuple(good if i == good_slot else bad for i in range(3)))
        assert audit_parent(parent) == 582 and len(parent) == 970
        contacts = tuple(tuple(map(abs, row)) for row in parent)
        assert reference is None or contacts == reference
        reference = contacts
        received, names = disguise(encode(parent).rows, 15893)
        positions, layer = mapped_seed(parent, received, names)
        counts = Counter(received)
        root, = (j for j, r in enumerate(layer.old) if all(a > 0 for a in r))
        modes = []
        for forced in (None, 0, 1, 2):
            required = () if forced is None else (positions[forced],)
            heads, (pair, labels, switches, d), mode = acquire_horn_heads(counts, required_heads=required)
            delta, _ = check_choices(received, pair, switches, labels)
            assert len(delta) == d == int(forced is not None and forced != good_slot)
            selected = layer.old[root][heads[root]]
            assert selected == positions[good_slot if forced is None else forced]
            scored = None
            if good_slot == 1 and forced is None:
                scored = native_from_selected(received, labels, switches)
            if good_slot == 1 and forced == 2:
                policies = {tuple(v-1 for v in s): h for s, h in labels.items()}
                scored = [physical(scopes(received), [policies]*2, 16, 896, w, target=min(delta)-1) for w in (2, 3)]
            modes.append((forced, d, mode, scored))
        result.append((good_slot, modes))
    return result


def affine_grid(side, target_pass):
    base = [tuple(v+1 for v in s) for s, _ in torus(side)]
    rng = Random(521+side)
    bits = {v: rng.randrange(2) for s in base for v in s}
    rhs = [sum(bits[v] for v in s) % 2 for s in base]
    rhs[0] ^= not target_pass
    source = parity_rows(base, rhs)
    assert (parity_source_word(source) is not None) == target_pass
    parent = one_seed_parent(source)
    n = audit_parent(parent)
    assert (recover_one_seed_affine(parent) is not None) == target_pass
    received, _ = disguise(encode(parent).rows, 85152+side)
    counts = Counter(received)
    heads, (pair, labels, switches, d), mode = acquire_horn_heads(counts)
    disagreement, _ = check_choices(received, pair, switches, labels)
    assert len(disagreement) == d == int(not target_pass)
    assert len(heads) == len(parent)
    native = None
    if side == 3 and target_pass:
        native = native_from_selected(received, labels, switches)
        try:
            acquire_binary_pair(counts)
        except ValueError:
            pass
        else:
            raise AssertionError("the older three-pair binary test solved this control")
    return side, len(bits), n, len(parent), len(received), mode, d, native


def thresholds():
    cutoff = Fraction(3, 32)
    eta = Fraction(32, 1 << 25)
    finite = []
    for m, thresholds in ((230, (39485, 39521, 39558)), (390, (66955, 67017, 67078)),
                          (970, (166534, 166686, 166840))):
        for shift, u in zip((-eta, 0, eta), thresholds):
            under = tuple_price_enclosure((12*m-1, 0, 1), u-1, 55)
            above = tuple_price_enclosure((12*m-1, 0, 1), u, 55)
            assert under[1] < cutoff+shift < above[0]
        finite.append((m, *thresholds))
    limits = {v: sparse_price(v, 50) for v in ("171.65", "171.84", "171.85", "172.03")}
    assert limits["171.65"][1]+eta < cutoff < limits["172.03"][0]-eta
    assert limits["171.84"][1] < cutoff < limits["171.85"][0]
    return finite, {v: float(bounds[0]) for v, bounds in limits.items()}


if __name__ == "__main__":
    print("All small head choices, least Horn models, and distinct one-seed cube compilers",
          every_head(), cube_masks(), flush=True)
    print("Three same-scope YES signings, every forced seed, and two numbered scores", selected_seed_controls(), flush=True)
    print("Signed affine sources behind one seed, correct and opposite syndromes",
          [affine_grid(side, valid) for side, valid in ((3, True), (3, False), (5, True))], flush=True)
    print("Finite repetition thresholds and rational sparse-limit prices", thresholds())
