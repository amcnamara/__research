"""Whole-query collisions, exact noisy-label overlap bounds and physical reference inversion."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from random import Random

from check_coded_inputs_for_the_physical_gap import proper_loss
from masked_gibbs_bits_on_a_common_query_distribution import MaskedParityPrint
from printed_row_substitutions_and_the_gibbs_mean import EDIT_RADIUS, anchor_sign_edits


def dot(a,b):
    return sum(x*y for x,y in zip(a,b,strict=True))


def tv(left,right):
    return sum(abs(x-y) for x,y in zip(left,right,strict=True))/2


def sqrt_labels(marginal, local):
    # A public low template is at the first atom and a high one at the second.
    return (marginal[0]*local[0][1], marginal[0]*local[0][0],
            marginal[1]*local[1][0], marginal[1]*local[1][1])


def approximate_controls():
    angles = [(F(1), F(0)), (F(40,41),F(9,41)), (F(4,5),F(3,5)),
              (F(7,25),F(24,25)), (F(0),F(1))]
    roots = [(F(20,29),F(21,29)),(F(3,5),F(4,5)),(F(7,25),F(24,25)),(F(1),F(0))]
    assert all(a*a+b*b == 1 for a,b in angles + roots)
    local = list(product(angles,repeat=2))
    tests = useful = leaky = 0
    for mu,nu in product(roots, repeat=2):
        source = tuple(v*v for v in mu)
        target = tuple(v*v for v in nu)
        distance = tv(source,target)
        eta = distance/2  # The midpoint law is a common reference.
        for e,f in product(local,repeat=2):
            ec = dot(source,[v*v for _,v in e])
            fc = dot(target,[v*v for _,v in f])
            a = sqrt_labels(mu,e)
            b = sqrt_labels(nu,f)
            flipped = (b[1],b[0],b[3],b[2])
            p,q,q_opposite = [tuple(x*x for x in u) for u in (a,b,flipped)]
            assert tv(p,q) <= distance+ec+fc and tv(p,q_opposite) >= 1-ec-fc
            difference = dot(a,b)-dot(a,flipped)
            assert difference >= F(1,2)-F(3,2)*(ec+fc+distance)
            if max(ec,fc)+eta < F(1,6):
                assert tv(p,q) < F(1,3) and tv(p,q_opposite) > F(2,3)
                assert difference > 0 and dot(a,b)**2 > dot(a,flipped)**2
                useful += 1
                leaky += eta > 0
            tests += 1
    assert leaky and useful
    return tests,useful,leaky


def physical_masking():
    rng = Random(81735)
    results = []
    for flag in (False,True):
        p = MaskedParityPrint(2,3,flag)
        choices = list(product(range(2),range(2),range(1 << p.switch_count)))
        readings = {}
        literal = 0
        for q in choices:
            a,b,switches = q
            loss = min(proper_loss(p.printer.source((a,b)),w) for w in range(32))
            assert loss == 2*(a^b)
            reader = {}
            indices = [i for i,_ in p.readouts]
            for j in range(p.switch_count):
                indices.extend(range(j*p.block_size,(j+1)*p.block_size))
            indices.extend(rng.randrange(p.rows) for _ in range(128))
            for i in indices:
                row = p.row(q,i)
                baseline = p.printer.row((a,b).__getitem__,i)
                block,offset = divmod(i,p.block_size)
                if block < p.switch_count and offset == 4 and switches & (1<<block):
                    assert row == (baseline[0],baseline[1],-baseline[2])
                else:
                    assert row == baseline
                reader[i] = row
                literal += 1
            for j in range(p.switch_count):
                helper = abs(reader[j*p.block_size+4][2])
                assert sum(abs(v) == helper for i in range(j*p.block_size,(j+1)*p.block_size)
                           for v in reader[i]) == 1
            readings[q] = reader
        cases = 0
        reference = {q: p.seed_from_rows(0,8,rows.__getitem__) for q,rows in readings.items()}
        for x in range(256):
            label = 1 ^ (x.bit_count() % 2)
            frequencies = Counter()
            for u,v,mask in choices:
                query,pad = p.encode(x,8,u,v,mask)
                true_bit = int(query[0] == query[1])
                assert true_bit ^ pad == label
                assert p.seed_from_rows(x,8,readings[query].__getitem__) == (u,v,mask)
                ref_u,ref_v,ref_mask = reference[query]
                assert ref_mask == mask and 1 ^ ref_u ^ ref_v ^ pad == label
                frequencies[query] += 1
                cases += 1
            assert all(frequencies[q] == 1 for q in choices)
        dimension = len(choices)
        assert dimension == 4*(1<<p.switch_count)
        # Keep the reference exact. Give input 1 five more fair private bits.
        collisions = Counter()
        for u,v,mask in choices:
            query,pad = p.encode(1,8,u,v,mask)
            ref_u,ref_v,_ = reference[query]
            for extra in range(32):
                claimed = 1 ^ ref_u ^ ref_v ^ pad ^ int(extra == 0)
                collisions[query,claimed] += 1
        assert all(collisions[q,0] == 31 and collisions[q,1] == 1 for q in choices)
        assert sum(collisions.values()) == 32*dimension
        # The unmodified reference decoder recovers the actual bit on these same rows.
        assert all((1 ^ reference[q][0] ^ reference[q][1]) == (q[0] == q[1])
                   for q in choices)
        # Retained (traced-out) tapes give diagonal collision probability 1/dimension.
        assert sum(F(1,dimension)**2 for _ in choices) == F(1,dimension)
        large = MaskedParityPrint(64,0,flag)
        patch = list(anchor_sign_edits(large.printer.baseline,1))[:2]
        assert len(patch) <= EDIT_RADIUS*large.rows
        assert all(i not in {j for j,_ in large.readouts} for i,_ in patch)
        for a,b in product(range(2),repeat=2):
            for i,new in patch:
                old = large.row((a,b,0),i)
                assert new == (-old[0],old[1],old[2])
        spurious = sum(collisions[q,1] for q in choices)
        results.append((p.rows,literal,cases,spurious,dimension,large.rows,len(patch)))
    return results


def omission_controls():
    # True physical low answers may be withheld. A claimed positive needs a witness.
    size = 8
    tested = 0
    for true in range(1<<size):
        if true.bit_count() != 4:
            continue
        for target in (0,1):
            correct = [target]*size
            # Include a constant decoder and a noninformative incorrect response.
            pairs = [(target,target) if i==0 else (target^1,target)
                     if true & (1<<i) else (target,target^1) for i in range(size)]
            pairs[1] = (target^1,target^1)
            for i in range(size):
                correct[i] = pairs[i][(true>>i)&1]
            assert sum(b == target for b in correct) == size-1
            reported = true
            while True:
                omitted = (true^reported).bit_count()
                values = [pair[(reported>>i)&1] for i,pair in enumerate(pairs)]
                assert sum(b == target for b in values) >= size-1-omitted
                if reported.bit_count() >= 3:
                    assert sum(b == target for b in values) > size//2
                tested += 1
                if not reported:
                    break
                reported = (reported-1)&true
    return tested


def predictor_controls():
    common = (F(1,4),)*4
    errors_seen = 0
    tested = 0
    for move in (F(0),F(1,16),F(1,8)):
        actual = (common[0]-move, common[1]+move, common[2], common[3])
        decoder_error = (F(0),F(1,8),F(0),F(1,16))
        for errors in product((F(0),F(1,3),F(1)), repeat=4):
            if dot(common,errors) > F(1,3):
                continue
            # Given each query, predictor and reduction use independent private coins.
            success = dot(actual,[(1-e)*(1-f)+e*f for e,f in zip(errors,decoder_error)])
            assert success >= 1-dot(common,errors)-move-dot(actual,decoder_error)
            errors_seen += move > 0 and dot(common,errors) > 0
            tested += 1
    assert errors_seen
    return tested,errors_seen


if __name__ == "__main__":
    print("Noisy response tests, usable cases and usable cases with leakage:",approximate_controls())
    print("Printed lengths, literal comparisons, exact seed inversions, spurious bad-tape witnesses, support sizes, edited lengths and rows:",physical_masking())
    print("Verifier batches with withheld true answers:",omission_controls())
    print("Average-predictor controls and nonzero leakage/error cases:",predictor_controls())
