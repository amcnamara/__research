"""Reproduce the compact charge projection, the planted law, and a genuine finite gap pair."""

from collections import Counter
from fractions import Fraction
from itertools import product
from random import Random

from arithmetic_routing_and_numbered_native_rows import IndexedNativePrint, compile_formula
from boolean_gates_in_four_lift_matchings import EVEN
from check_sat_loss_at_five_row_junctions import print_native
from physical_energy_on_projected_xor_charges import ChargeProjection, body_forms, charge_checks
from signed_pair_summaries_on_affine_sat import clauses_for


def header_triples(h):
    return tuple((i + 1, i + h + 1, i + 2*h + 1) for i in range(h))


def literal_from_group(lift, row_index, template, private):
    raw_block, local = divmod(row_index, len(template))
    g, slot = divmod(raw_block, 16)
    key, mask = lift.base[g]
    t = EVEN[slot // 4]
    sites = tuple(1 + 2*f + ((t >> i) & 1) for i, f in enumerate(key))
    ordinary = clauses_for((sites,), (mask >> t) & 1)[slot % 4]
    anchor = 1 + 2*lift.fibers
    names = (*ordinary, anchor, *(anchor + raw_block*private+j for j in range(1, private+1)))
    return tuple(names[abs(v)-1] * (1 if v > 0 else -1) for v in template[local])


def projection_checks():
    header = header_triples(3)
    body = ((1, 5, 9), (2, 6, 7), (3, 4, 8), (1, 6, 8))
    scopes = header + body
    tables = [ChargeProjection(header, body, decorated) for decorated in (False, True)]
    bases = [compile_formula(clauses_for(scopes, b << len(header))) for b in (0, 15)]
    templates = [print_native(((1, 2, 3),), flag) for flag in (False, True)]
    totals = Counter()
    for bits in range(16):
        lift = compile_formula(clauses_for(scopes, bits << len(header)))
        assert lift.fibers == bases[0].fibers == bases[1].fibers
        assert len(lift.base) == len(bases[0].base) == len(bases[1].base)
        for i, group in enumerate(lift.base):
            body_row = i // (14 * 124) - len(header)
            endpoint = (bits >> body_row) & 1 if 0 <= body_row < len(body) else 0
            assert group == bases[endpoint].base[i]
        totals['compact groups compared'] += len(lift.base)
        for projection, (anchor, last, (template,)) in zip(tables, templates, strict=True):
            def bit(e):
                return (bits >> e) & 1
            assert projection.read_word(lambda j: projection.row(bit, j)) == bits
            rng = Random(276574)
            addresses = [projection.charge_row(e) for e in range(len(body))]
            addresses += [rng.randrange(projection.zeros.rows) for _ in range(3000)]
            for row in addresses:
                expected = literal_from_group(lift, row, template, last-anchor)
                assert projection.row(bit, row) == expected
                totals['literal signed rows compared'] += 1
    # Without the fixed matching prefix, an earlier charge can affect a later packet.
    bare = ((1, 2, 3), (1, 2, 4))
    crossed = [IndexedNativePrint(clauses_for(bare, b), False).row(534741) for b in (0, 1)]
    assert crossed == [(301672, -301675, 10981), (301672, -301675, 12453)]
    return dict(totals), [p.zeros.rows for p in tables], crossed


def planted_cycle(h):
    header = header_triples(h)
    body = tuple((header[(i+1) % h][0], b, c) for i, (_, b, c) in enumerate(header))
    forms = body_forms(header, body)
    checks = charge_checks(header, body)
    assert checks == [(1 << h)-1]
    law = Counter(sum(((row & x).bit_count() % 2) << i for i, row in enumerate(forms))
                  for x in range(1 << (2*h)))
    assert set(law) == {b for b in range(1 << h) if b.bit_count() % 2 == 0}
    marginals = 0
    for mask in range((1 << h)-1):
        masses = Counter()
        for word, count in law.items():
            masses[word & mask] += count
        assert len(masses) == 1 << mask.bit_count() and len(set(masses.values())) == 1
        marginals += len(masses)
    projection = ChargeProjection(header, body, False)
    # Adaptively choose a previously unread charge and inspect its literal row.
    def transcript(b):
        where, seen, replies = 0, set(), []
        for _ in range(h-1):
            observed = projection.row(lambda i: (b >> i) & 1, projection.charge_row(where))
            seen.add(where)
            replies.append(observed)
            if len(seen) < h:
                where = (where + 1 + (observed[2] > 0)) % h
                while where in seen:
                    where = (where+1) % h
        return tuple(replies)
    left = Counter(transcript(b) for b in law)
    right = Counter(transcript(b) for b in range(1 << h))
    assert all(right[k] == 2*v for k, v in left.items()) and right.keys() == left.keys()
    return len(law), marginals, len(left)


def gap_fixture(h=7):
    header = header_triples(h)
    body = tuple((a+1, h+b+1, 2*h+c+1) for c, a, b in product(range(h), repeat=3)
                 if not a == b == c)
    rng = Random(2)
    square = h*h
    full = (1 << square)-1
    slices = [rng.getrandbits(square) for _ in range(h)]
    slices = [v ^ full if v >> (i*h+i) & 1 else v for i, v in enumerate(slices)]
    charges = sum(((slices[c-2*h-1] >> ((a-1)*h+b-h-1)) & 1) << i for i, (a, b, c) in enumerate(body))
    return header, body, charges, slices


def true_gap(h=7):
    header, body, charges, slices = gap_fixture(h)
    square = h*h
    full = (1 << square)-1
    checks = charge_checks(header, body)
    assert any((w & charges).bit_count() % 2 for w in checks)
    row = (1 << h)-1
    repeats = full // row
    # Fix two gauge bits. For each remaining pair of shore words optimize each
    # third-shore bit independently, including any mismatch of a header row.
    scores = []
    for aa in range(0, 1 << h, 2):
        amask = sum(row << (i*h) for i in range(h) if aa >> i & 1)
        for bb in range(0, 1 << h, 2):
            mask = amask ^ (repeats*bb)
            costs = [(v ^ mask).bit_count() for v in slices]
            scores.append(sum(min(c, square-c) for c in costs))
    optimum = min(scores)
    M = h**3
    assert optimum == 132 and 8*optimum >= 3*M
    outputs = []
    for decorated in (False, True):
        projection = ChargeProjection(header, body, decorated)
        assert projection.read_word(lambda r: projection.row(lambda e: (charges >> e) & 1, r)) == charges
        raw = projection.zeros
        m, baseline, n = 4*M, 4*14*M, raw.rows
        separation = (baseline + Fraction(3*m, 32)) / n
        lower = Fraction(baseline + 2*optimum, n)
        upper = (baseline + Fraction(2*m, 497)) / n + Fraction(1, 76*2**123) + Fraction(8192, 2**256)
        assert lower - separation > Fraction(1, 2**26) and separation - upper > Fraction(1, 2**26)
        outputs.append((n, raw.sites, float(separation-upper), float(lower-separation)))
    return optimum, len(scores), len(checks), outputs


if __name__ == '__main__':
    print('Complete projection controls, microscopic print sizes and header-free counterexample:',
          projection_checks(), flush=True)
    print('Even-cycle image, exact projected marginal entries and adaptive transcript types:',
          [planted_cycle(h) for h in range(3, 8)], flush=True)
    print('Finite gap minimum, optimized shore pairs, parity tests and both physical margins:',
          true_gap(), flush=True)
