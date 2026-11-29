"""Anonymous line products, signed labelled pivot fibers, and direct scores on both private printers."""

from collections import Counter
from functools import reduce
from itertools import permutations, product
from operator import xor
from random import Random

from check_a_public_pauli_table_on_the_full_folded_sat_gap import actual_atoms
from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import transformed
from public_pauli_labels_on_folded_sat_stars import FoldedStarPrint
from reconstructing_pauli_factors_from_received_row_planes import (
    canonical_span, factors, read_native_word, read_star_word, wedge,
)
from rounding_named_pauli_clause_measurements import lines, multiply, ordinary_loss, symplectic, y_count


def local_checks():
    local = list(lines(2))
    lift = lambda a: a | ((y_count(a, 2) % 2) << 4)
    assert len(canonical_span(lift(a) ^ lift(1) for a in range(1, 16))) == 5
    w = [wedge(lift(a), lift(b), 5) for a, b, _, _ in local]
    assert len(canonical_span(w)) == 9 and reduce(xor, w) == 0
    classes = Counter()
    for f in range(1 << 10):
        weight = sum((f & vector).bit_count() % 2 for vector in w)
        classes[weight] += 1
    assert classes[0] == 2 and 15 not in classes
    counts = []
    perms = [p for a, b, c, _ in local for p in permutations((a, b, c))]
    for r in (1, 2):
        sites = {t: i+1 for i, t in enumerate(product(range(1, 16), repeat=r))}
        scopes = {tuple(sorted(sites[t] for t in zip(*row))) for row in product(perms, repeat=r)}
        dims = factors(sorted(scopes))[1]
        assert dims == (5*r, r, r)
        counts.append((r, len(sites), len(scopes), dims))
    return len(w), sum(classes.values()), counts


def paired_stars():
    """Two genuinely dense axes per name. Overlapping sixty-site windows span the full line law."""
    rng = Random(19876)
    local = {q: [a for a in range(1, 16) if a != q and not symplectic(a, q, 2)] for q in range(1, 16)}
    sites = dict(zip(product(range(1, 16), repeat=2), range(1, 226)))
    rows = []
    p = 450
    for q in sites:
        aa = list(product(*(local[v] for v in q)))
        rng.shuffle(aa)
        for step in (0, 6):
            p += 1
            for j, a in enumerate(aa[step:step+30]):
                b = tuple(t ^ s for t, s in zip(a, q))
                omega = sum(multiply(t, s, 2)//2 for t, s in zip(a, b)) % 2
                side = int(j >= 15)
                left = rng.randrange(2)
                right = 1 ^ omega ^ side ^ left
                rows.append(((-1)**side*p, (-1)**left*sites[a], (-1)**right*(225+sites[b])))
    return rows


def real_signed_fiber():
    """Visit every conditional row label at a true folded tuple, keeping a shared row in each batch."""
    rng = Random(10477)
    banks = {side: [(x, y, phase) for _, v, s, x, y, phase, _ in actual_atoms() if v == 0 and s == side]
             for side in (0, 1)}
    old = []
    for j in range(30):
        side = int(j >= 15)
        x, y, h = rng.choice(banks[side])
        flip = rng.randrange(2)
        old.append((side, (-1)**flip*x, (-1)**(flip ^ h)*y, (2*j, 2*j+1)))
    printer = FoldedStarPrint(2)
    for q, pivot_sign in product(range(1, 16), range(2)):
        options = list(product((a for a in range(1, 16) if a != q and not symplectic(a, q, 2)), range(2)))
        for level in range(2*len(options)-1):
            for_first = max(0, level-len(options)+1)
            for_rest = min(level, len(options)-1) if level < len(options) else 0
            rows = [(*edge, *options[for_first if j == 0 else for_rest]) for j, edge in enumerate(old)]
            printer.star(10000, q, pivot_sign, rows)
    return printer


def signed_tests():
    output = []
    for name, rows, dim in (("strict paired", paired_stars(), (12, 2, 2)),
                            ("folded signed", real_signed_fiber().clauses, (36, 436, 1))):
        raw, _ = transformed(rows, Random(71812))
        word, r, actual = read_star_word(raw)
        assert actual == dim and r == dim[-1]
        loss = ordinary_loss(raw, word)
        assert 32*loss < 3*len(raw)
        report = []
        for decorated in (False, True):
            _, _, blocks = print_native(rows, decorated)
            observed, _ = transformed([e for block in blocks for e in block], Random(54213+decorated))
            del blocks
            recovered, k, measures = read_native_word(observed)
            native = ordinary_loss(observed, recovered)
            assert (k, measures) == (r, dim) and 32*native < 3*len(rows)
            report.append((len(observed), native))
        output.append((name, len(rows), len(word), dim, loss, report))
    return output


if __name__ == "__main__":
    print("Local wedges, possible forms and complete unsigned products", local_checks())
    print("Raw recovery, restricted form ranks and hidden physical witnesses", signed_tests())
