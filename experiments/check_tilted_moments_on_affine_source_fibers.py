"""Exhaustive affine-moment controls and a growing connected high-rank source."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from random import Random

from affine_residuals_at_five_row_junctions import AffineResidual, independent_pins, tilt_witness, under_threshold
from check_parity_scores_at_five_row_junctions import realize_source_word
from parity_scores_at_five_row_junctions import SourcePackets
from signed_pair_summaries_on_affine_sat import clauses_for
from tilted_moments_on_affine_source_fibers import negative_direction, score, tilt_matrix, walsh_moments


def direct(source, word):
    data = {v: (word >> i) & 1 for i, v in enumerate(source.names)}
    return sum(not any(data[abs(v)] ^ (v < 0) for v in row) for row in source.ordinary)


def local_controls():
    rng = Random(1971)
    pairs = restrictions = witnessed = 0
    outcomes = Counter()
    for n in range(4, 10):
        choices = list(combinations(range(1,n+1), 3))
        for trial in range(35):
            rng.shuffle(choices)
            m = rng.randrange(min(n+1,len(choices)))
            e = rng.randint(1,min(18,len(choices)-m))
            rows = clauses_for(choices[:m],rng.getrandbits(m))
            rows.extend(tuple(v if rng.randrange(2) else -v for v in c) for c in choices[m:m+e])
            source = SourcePackets.recognize(rows)
            fiber = AffineResidual.from_source(source)
            if fiber is None:
                assert tilt_witness(source) is None
                outcomes["inconsistent"] += 1
                continue
            table = fiber.table
            words = [8*direct(source,fiber.lift(z)) for z in range(1 << len(fiber.directions))]
            exact = tuple(F(sum(x**i for x in words),len(words)) for i in range(4))
            assert exact == walsh_moments(table)
            pairs += len(words)
            for size in (len(rows), max(1,e//2), 1, 4*e):
                matrix = tilt_matrix(table, size)
                assert matrix == tuple(F(sum((4*x-3*size)*x**j for x in words),len(words)) for j in range(3))
                tilt = negative_direction(matrix)
                if tilt is not None:
                    assert score(matrix,tilt) < 0 and 4*min(words) < 3*size
                else:
                    assert matrix[0]>=0 and matrix[2]>=0 and matrix[0]*matrix[2]>=matrix[1]**2
                restrictions += 1
            answer = tilt_witness(source)
            if answer is None:
                assert negative_direction(tilt_matrix(table, len(rows))) is None
                outcomes["inconclusive"] += 1
            else:
                assert 32*direct(source,answer) < 3*len(rows)
                witnessed += 1
    # Singular positive-semidefinite forms and a negative off-diagonal at zero leading minor.
    for matrix in ((0,0,0),(0,0,5),(4,-6,9),(0,-3,17),(15,8,2),(2,0,-1),(-1,0,2)):
        direction = negative_direction(matrix)
        assert (direction is None) == (matrix[0]>=0 and matrix[2]>=0 and matrix[0]*matrix[2]>=matrix[1]**2)
        if direction is not None:
            assert score(matrix,direction) < 0
    return pairs, restrictions, witnessed, dict(outcomes)


def growing_source(k):
    """Four anchored zeros, three k-name alias groups, and fresh pairs joined to a common source name."""
    if k < 7 or k % 7:
        raise ValueError("use a positive multiple of seven at least seven")
    copies = [list(range(5+j*k,5+(j+1)*k)) for j in range(3)]
    holds = list(combinations(range(1,5), 3))
    holds.extend((1,group[0],other) for group in copies for other in group[1:])
    rows = clauses_for(holds, 0)
    for i, j, l in product(range(k),repeat=3):
        corner = 1+(i+j+l)%7
        sites = (copies[0][i],copies[1][j],copies[2][l])
        rows.append(tuple(-v if corner >> b & 1 else v for b,v in enumerate(sites)))
    copies_per_corner = k**3//7
    extra = 2*(copies_per_corner//16)
    first = 5+3*k
    rows.extend((copies[0][0] if i%2 else -copies[0][0], first+2*i, first+2*i+1) for i in range(extra))
    return rows, copies_per_corner, extra


def growth_controls():
    reports = []
    for k in (14, 21):
        rows, copies, extra = growing_source(k)
        source = SourcePackets.recognize(rows)
        m,e = len(source.equations),len(source.ordinary)
        fiber = AffineResidual.from_source(source)
        assert set(fiber.local_ranks)=={3} and len(fiber.directions)==3+2*extra
        assert m==3*k+1 and e==7*copies+extra and 3*e>52*m
        table = fiber.table
        basis, chosen = independent_pins(table)
        largest = max(abs(c) for h,c in table.items() if h)
        credit = sum(abs(table[h]) for h in chosen)
        assert largest==copies and 4*(table[0]-max(largest,credit)) >= 3*len(rows)
        assert len(basis)==3+2*extra and extra<=copies//8
        # The displayed tilt is W-8K-L, with W=8V and E[U]=L/8.
        matrix = tilt_matrix(table,len(rows))
        assert score(matrix,(-8*copies-extra,1)) < 0
        word = tilt_witness(source)
        assert word is not None and 32*direct(source,word)<3*len(rows)
        assert fiber.lift(under_threshold(table,len(rows))) == word
        # All-zero source roots and fresh literal pair ones give a perfect assignment.
        planted = sum(1 << i for i,v in enumerate(source.names) if v>=5+3*k)
        assert direct(source,planted)==0
        assert all((mask & planted).bit_count()%2==rhs for mask,rhs in source.equations)
        native = [realize_source_word(rows,word,d) for d in (False,True)] if k==14 else []
        reports.append((k,m,e,len(basis),largest,credit,direct(source,word),native))
    return reports


def inconclusive_perfect():
    rows = [(3*i+1,3*i+2,3*i+3) for i in range(256)]
    source = SourcePackets.recognize(rows)
    model = AffineResidual.from_source(source)
    matrix = tilt_matrix(model.table,len(rows))
    assert negative_direction(matrix) is None and tilt_witness(source) is None
    free = under_threshold(model.table,len(rows))
    assert free is not None and direct(source,model.lift(free))==0
    return matrix


if __name__ == "__main__":
    print("Exact affine words, moment matrices, passes and other outcomes", local_controls())
    print("Alias size, intact/ordinary counts, supported rank, actual pin credits, loss and native rows", growth_controls())
    print("Positive-semidefinite tilt on 256 simultaneously satisfiable ordinary triples", inconclusive_perfect())
