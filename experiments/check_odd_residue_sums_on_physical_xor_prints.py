"""Exact checks on ternary phases, native address bits, dependent rows and growing moduli."""

from collections import Counter
from fractions import Fraction
from itertools import product
from random import Random

from check_physical_energy_on_projected_xor_charges import header_triples
from odd_residue_sums_on_physical_xor_prints import (
    charge_sum, even_residue_tv, even_residues, field_bit, masked_parity_read, physical_mask_terms, separated_blocks,
)
from physical_energy_on_projected_xor_charges import ChargeProjection, body_forms


def norm3(counts):
    a, b, c = counts
    return a*a + b*b + c*c - a*b - a*c - b*c


def cubes():
    records = []
    for width in range(1, 4):
        size = 1 << width
        signs = [(-1)**(width-i.bit_count()) for i in range(size)]
        best = count = 0
        for word in product(range(3), repeat=size):
            if sum(s*x for s, x in zip(signs, word)) % 3:
                count += 1
                best = max(best, norm3([word.count(i) for i in range(3)]))
        assert best == size*size-3*(size-1)
        records.append((width, count, best, size*size))
    # All possible multisets on the four-bit cube, with a nonconstant extremizer.
    assert max(norm3((a, b, 16-a-b)) for a in range(16) for b in range(16-a+1)
               if max(a, b, 16-a-b) < 16) == 211
    return records


def exterior_checks():
    # Two selected maximal scopes are disjoint. The other two four-bit scopes
    # share exterior names, and the two smaller scopes sit inside the selected ones.
    header = header_triples(8)
    indices = ((0, 1, 2), (3, 4, 5), (0, 2, 2), (3, 5, 5), (0, 6, 7), (3, 6, 7))
    body = [(header[i][0], header[j][1], header[k][2]) for i, j, k in indices]
    forms = body_forms(header, body)
    coeff = (1, 2, 2, 1, 2, 1)
    chosen = separated_blocks(forms, coeff, 3)
    assert chosen == (0, 1)
    into = [[i for i, f in enumerate(forms) if f & forms[j]] for j in chosen]
    assert set(into[0]).isdisjoint(into[1]) and len(into[0]+into[1]) == len(forms)
    mask = forms[0] | forms[1]
    counts = Counter()
    for x in range(1 << 16):
        a, b = (sum(coeff[i]*((forms[i] & x).bit_count() % 2) for i in group) % 3 for group in into)
        counts[x & ~mask, a, b] += 1
    for outside in {t[0] for t in counts}:
        joint = [[counts[outside, i, j] for j in range(3)] for i in range(3)]
        left = [sum(row) for row in joint]
        right = list(map(sum, zip(*joint)))
        for i, j in product(range(3), repeat=2):
            assert joint[i][j]*256 == left[i]*right[j]
        assert norm3(left) <= 211*256 and norm3(right) <= 211*256
    return len({k[0] for k in counts}), chosen, sum(counts.values())


def printed_terms():
    header = header_triples(5)
    body = [(header[(i+1) % 5][0], b, c) for i, (_, b, c) in enumerate(header)]
    rng = Random(77431)
    checked = 0
    for decorated in (False, True):
        p = ChargeProjection(header, body, decorated)
        terms = [(rng.randrange(p.zeros.rows), rng.randrange(3), rng.randrange(-1, 24), rng.randrange(-8, 9))
                 for _ in range(64)]
        terms.extend((p.charge_row(j), 2, -1, j + 1) for j in range(len(body)))
        for prime in (3, 5, 11):
            offset, coeff = charge_sum(p, terms, prime)
            for w in range(1 << len(body)):
                literal_sum = sum(a * field_bit(p.row(lambda i: (w >> i) & 1, row)[v], k)
                                  for row, v, k, a in terms)
                assert (literal_sum-offset-sum(a*((w>>j)&1) for j,a in enumerate(coeff))) % prime == 0
                checked += len(terms)
            for mask in range(32):
                support = 29
                extra, selected = physical_mask_terms(p, support, mask)
                off, coeff = charge_sum(p, selected, prime)
                for w in range(32):
                    residue = extra + off + sum(a*((w>>j)&1) for j, a in enumerate(coeff))
                    assert (residue - ((w ^ mask) & support).bit_count()) % prime == 0
                    checked += 1
    return checked


def cycles_and_repetitions():
    checks = 0
    for h in range(3, 8):
        for coeff in product(range(3), repeat=h):
            even, fair = Counter(), Counter()
            for w in range(1 << h):
                v = sum(a*((w >> i) & 1) for i, a in enumerate(coeff)) % 3
                fair[v] += 1
                if w.bit_count() % 2 == 0:
                    even[v] += 1
            difference = [2*even[j] - fair[j] for j in range(3)]
            assert norm3(difference) == (3**h if all(coeff) else 0)
            checks += 1
    header = header_triples(4)
    body = [e for i, (_, b, c) in enumerate(header) for e in [(header[(i+1)%4][0], b, c)]*2]
    p = ChargeProjection(header, body, False)
    _, coeff = charge_sum(p, [(p.charge_row(i), 2, -1, (-1)**i) for i in range(8)], 3)
    forms = body_forms(header, body)
    assert all(sum(a*((x&f).bit_count()%2) for a, f in zip(coeff, forms)) % 3 == 0 for x in range(256))
    fair0 = sum(sum(a*((w>>i)&1) for i, a in enumerate(coeff)) % 3 == 0 for w in range(256))
    assert Fraction(fair0, 256) == (1 + 2*Fraction(1, 4**4))/3
    return checks, fair0, 256


def eisenstein_product(z, w):
    a, b = z
    c, d = w
    return a*c-b*d, a*d+b*c-b*d


def residue_transcripts(h=7, depth=3):
    header = header_triples(h)
    body = [(header[(i+1) % h][0], b, c) for i, (_, b, c) in enumerate(header)]
    projection = ChargeProjection(header, body, True)
    roots = ((1, 0), (0, 1), (-1, -1))
    checks = 0
    for adaptive in (False, True):
        policies = {}
        for level in range(depth):
            for prefix in product(range(3), repeat=level):
                address = sum((1+a)*4**i for i, a in enumerate(prefix)) if adaptive else 0
                rng = Random(73549 + 6977*level + address)
                terms = [(projection.charge_row(e), 2, -1, rng.randrange(3)) for e in range(h)]
                policies[prefix] = charge_sum(projection, terms, 3)
        fair, even = Counter(), Counter()
        for word in range(1 << h):
            history = ()
            for _ in range(depth):
                offset, coeff = policies[history]
                reply = (offset + sum(a*((word>>i)&1) for i, a in enumerate(coeff))) % 3
                history += (reply,)
            fair[history] += 1
            if word.bit_count() % 2 == 0:
                even[history] += 1
        for leaf in product(range(3), repeat=depth):
            rows = [policies[leaf[:j]] for j in range(depth)]
            real = omega = 0
            for freq in product(range(3), repeat=depth):
                phase = sum(k*(row[0]-value) for k, row, value in zip(freq, rows, leaf))
                term = roots[phase % 3]
                for i in range(h):
                    a, b = roots[sum(k*row[1][i] for k, row in zip(freq, rows)) % 3]
                    term = eisenstein_product(term, (1-a, -b))
                real += term[0]
                omega += term[1]
                checks += 1
            difference = 2*even[leaf]-fair[leaf]
            assert (real, omega) == (3**depth*difference, 0)
            assert difference*difference <= 3**h
    return checks


def growing_moduli():
    tv = [(n, p, float(even_residue_tv(n, p))) for n in (64, 256, 1024) for p in (3, 7, 17, 37, 67)]
    controls = 0
    for h in (3, 6, 9):
        support = (1 << h)-1
        for p in (3, 5, 7, 11):
            errors = Counter()
            even, fair = even_residues(h, p)
            for w in range(1 << h):
                signed = [0]*p
                wrong = 0
                parity = w.bit_count() % 2
                for mask in range(1 << h):
                    signed[(w ^ mask).bit_count() % p] += (-1)**(mask.bit_count() % 2)
                    wrong += masked_parity_read(w, support, mask, p) != parity
                assert signed == [(-1)**parity*(2*e-f) for e, f in zip(even, fair, strict=True)]
                errors[wrong] += 1
                controls += 1
            assert len(errors) == 1 and Fraction(next(iter(errors)), 1 << h) <= Fraction(h, p*p)
    return controls, tv


if __name__ == '__main__':
    print('Exhaustive nonconstant cube phases:', cubes(), flush=True)
    print('Conditional exteriors, maximal block indices and seed words:', exterior_checks(), flush=True)
    print('Literal modular contributions and masked sums checked:', printed_terms(), flush=True)
    print('Cycle characters and zero-residue repeated-scope fair count:', cycles_and_repetitions(), flush=True)
    print('Exact characters for all fixed and adaptive residue transcripts:', residue_transcripts(), flush=True)
    print('Uniform-mask parity controls and exact-TV examples:', growing_moduli(), flush=True)
