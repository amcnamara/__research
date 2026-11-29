"""Signed row controls, optimal adaptive query trees and genuinely nongroup Latin tables."""

from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import combinations, product
from math import comb
from random import Random

from balanced_native_witnesses_from_seven_windows import balanced_source, extend_word
from check_sat_loss_at_five_row_junctions import literal_masks, loss
from completing_balanced_physical_witnesses import affine_chain
from one_hidden_witness_and_latin_source_operations import (
    LatinSource, OutlierCorrection, outlier_source, outlier_word, read_tag_literal,
    steiner, ternary_partition_source,
)
from passive_packet_perfect_sample import coin, weighted_index
from retained_witnesses_for_exact_balanced_completion import AffineWitnesses, combination, partition_source
from uniformizing_scored_affine_witness_guides import ScoredLatinUniform


def verify_connected(sites, rows):
    supports = {tuple(sorted(map(abs,row))) for row in rows}
    assert all(len(scope) == len(set(scope)) == 3 for scope in supports)
    seen = {1}
    while len(seen) < sites:
        following = seen | {v for scope in supports if seen.intersection(scope) for v in scope}
        assert following != seen
        seen = following
    return max(Counter(abs(v) for row in rows for v in row).values())


def literal_outliers():
    base_sites,base,_ = affine_chain(1)
    common = {x for x in range(1 << base_sites) if not loss(literal_masks(base),x)}
    raw_words = rows_priced = signed_reads = 0
    for cells in (3,4):
        all_zero = outlier_source(base_sites,base,cells,0)[1]
        for secret in range(1 << cells):
            sites, rows = outlier_source(base_sites,base,cells,secret)
            assert len(rows) == len(base)+22*cells+base_sites
            assert [list(map(abs,row)) for row in rows] == [list(map(abs,row)) for row in all_zero]
            assert sum(x != y for r,s in zip(rows,all_zero) for x,y in zip(r,s)) == secret.bit_count()
            assert verify_connected(sites,rows) == 19
            masks = literal_masks(rows)
            assert sum(read_tag_literal(rows,len(base),base_sites,i) << i for i in range(cells)) == secret
            signed_reads += cells
            literal = set()
            for active, tags in product(range(1 << cells),repeat=2):
                high = sum((((active >> j) & 1)+2*((tags >> j) & 1)) << (base_sites+6*j)
                           for j in range(cells))
                for x in range(1 << base_sites):
                    word = high | x
                    if not loss(masks,word):
                        literal.add(word)
                    raw_words += 1
                    rows_priced += len(rows)
            # On the four omitted pad coordinates the four literal even triples force zero.
            for w in range(16):
                assert all(sum((w >> j) & 1 for j in c) % 2 == 0
                           for c in combinations(range(4),3)) == (w == 0)
            assert literal == common | {outlier_word(base_sites,cells,secret)}
    return raw_words, rows_priced, signed_reads


def maximum_safe_identification(k):
    signs = [sum(1 << j for j in range(1 << k) if j >> i & 1) for i in range(k)]

    @cache
    def value(tags, bits, probes):
        if tags.bit_count() <= probes+1:
            return tags.bit_count()
        best = 0
        if bits:
            for mask in signs:
                yes = tags & mask
                if yes and yes != tags:
                    best = max(best, value(yes,bits-1,probes)+value(tags ^ yes,bits-1,probes))
        if probes:
            todo = tags
            while todo:
                test = todo & -todo
                best = max(best, 1+value(tags ^ test,bits,probes-1))
                todo ^= test
        return best

    return value


def query_tree_controls():
    trees = intervals = 0
    for k in (2,3,4):
        number = 1 << k
        value = maximum_safe_identification(k)
        domain = (1 << number)-1
        for b in range(k+1):
            for probes in range(min(number,5)+1):
                left = 1 << (k-b)
                full = number if probes >= left-1 else probes*(1 << b)
                assert value(domain,b,probes) == full
                trees += 1
    class Shift:
        def __init__(self, start):
            self.start = start

        def randrange(self, n):
            assert 0 <= self.start < n
            return self.start

    for k in (3,4,5):
        for b in range(k+1):
            left = 1 << (k-b)
            for probes in sorted({0,1,2,max(0,left-2),left-1,left}):
                routine = OutlierCorrection(1,k,9,b,probes)
                for secret in range(1 << k):
                    star = outlier_word(1,k,secret)
                    hits = 0
                    for start in range(left):
                        reads, tests = [], []
                        def read(i):
                            reads.append(i)
                            return (secret >> i) & 1
                        def test(word):
                            tests.append(word)
                            return word == star
                        word = routine.inspect(read,test,Shift(start))
                        assert word is None or word == star
                        assert len(set(reads)) == len(reads) <= b and len(tests) <= probes
                        hits += word is not None
                        intervals += 1
                    assert F(hits,left) == routine.coverage
    return trees, intervals


def exact_budget_controls(rng):
    controls = real_draws = 0
    for k in (3,4,6,9):
        for b in range(k+1):
            for probes in (0,1,2,5,19):
                for common_size in (2,4,8,64):
                    size = common_size+1
                    e = F(common_size.bit_length(),size**2)
                    routine = OutlierCorrection(1,k,size,b,probes)
                    p,h = F(1,size),routine.coverage
                    if h >= p:
                        rare, spent = p/h*h, 0
                    else:
                        wait = (p-h)/(1-h)
                        rare, spent = h+(1-h)*wait, (1-h)*wait/e
                    assert rare == p and (1-rare)/common_size == p
                    assert spent == routine.guide_price(e)
                    controls += 1
    for secret in range(8):
        base_sites,base,_ = affine_chain(1)
        sites,rows = outlier_source(base_sites,base,3,secret)
        common = [x for x in range(8) if not loss(literal_masks(base),x)]
        star = outlier_word(base_sites,3,secret)
        permitted = set(common) | {star}
        for b,probes in ((0,0),(1,0),(1,1),(2,1),(3,0)):
            routine = OutlierCorrection(base_sites,3,len(permitted),b,probes)
            for _ in range(12):
                scans = [0,0]
                def read(i):
                    scans[0] += 1
                    return read_tag_literal(rows,len(base),base_sites,i)
                def test(x):
                    scans[1] += 1
                    return x in permitted
                def guide(gen):
                    return star if coin(F(3,25),gen) else gen.choice(common)
                x = routine.draw(lambda gen:gen.choice(common),guide,read,test,rng)
                assert x in permitted and scans[0] <= b and scans[1] <= probes and x < 1 << sites
                real_draws += 1
    return controls, real_draws


def physical_controls():
    base_sites,base,_ = affine_chain(1)
    sites,rows = outlier_source(base_sites,base,3,5)
    registers, expanded = balanced_source(sites,rows)
    common = [x for x in range(8) if not loss(literal_masks(base),x)]
    star = outlier_word(base_sites,3,5)
    reports = common+[star,outlier_word(base_sites,3,2)]
    scored = 0
    for x in reports:
        word = extend_word(sites+2,x,0)
        failed = sum(not any(((word >> (abs(lit)-1)) & 1) == (lit > 0) for lit in row) for row in expanded)
        assert (failed == 0) == (x in common or x == star)
        scored += len(expanded)
    program_rows = 48*comb(registers+2,3)
    atoms = 0
    for d in (2,3,4):
        m = (1 << d)+1
        e = F(d+1,m**2)
        reverse = F(1,m**2)*(1/e+(m-1)**2/(1-e))
        delta = F(1,1 << (8*d+16))
        label_count = 4*m
        nu = F(1,1 << d)
        weights = [1+F(i%5,512) if i < 2*m else delta/(2*m) for i in range(label_count)]
        z = sum(weights)
        cost = F(0)
        rare = sum(weights[2*(m-1):2*m])/z
        assert F(1,m)/(F(129,128)+delta/(2*m)) <= rare
        for i,w in enumerate(weights):
            guide = (e if i//2 == m-1 else (1-e)/(m-1))/2 if i < 2*m else F(0)
            q = (1-nu)*guide+nu/label_count
            for split in (F(1,3),F(2,3)):
                cost += (w*split/z)**2/(q*split)
                atoms += 1
        assert cost <= F(129,128)**2*reverse/(1-nu)+label_count*delta**2/nu
    return scored, registers, program_rows, atoms


def noisy_report_posteriors():
    leaves = survivors = 0
    for k in (3,4,5):
        size = 1 << k
        for b in range(k):
            left = 1 << (k-b)
            for probes in range(min(3,left-2)+1):
                groups = {}
                verified = set()
                for secret in range(size):
                    transcript = []
                    free = list(range(k))
                    step = 0
                    history = 0
                    for j in range(b):
                        if j < probes:
                            guess = (history+3*j) % size
                            if guess == secret:
                                break
                            transcript.append(("miss",guess))
                            step += 1
                        site = free.pop((history+j) % len(free))
                        result = (secret >> site) & 1
                        transcript.append((site,result))
                        history = 2*history+result
                    else:
                        while step < probes:
                            guess = (history+3*step) % size
                            if guess == secret:
                                break
                            transcript.append(("miss",guess))
                            step += 1
                        else:
                            groups.setdefault(tuple(transcript),[]).append(secret)
                            continue
                    verified.add(secret)
                assert len(verified) <= (1 << b)*probes
                correct = wrong = F(0)
                for transcript, possible in groups.items():
                    assert len(possible) >= left-probes
                    # A variable number of guide draws all landed on common witnesses.
                    work = 1+sum(v for name,v in transcript if name != "miss")
                    likelihood = F(7,8)**work/size
                    final = min(possible)
                    correct += likelihood*sum(j == final for j in possible)
                    wrong += likelihood*sum(j != final for j in possible)
                    leaves += 1
                    survivors += len(possible)
                assert correct <= wrong/(left-probes-1)
    return leaves, survivors


def distance_controls():
    results = []
    for n in (12,18,24):
        sites,rows = partition_source(n,Random(n))
        code = AffineWitnesses(sites,rows)
        secret = Random(n+7).getrandbits(sites)
        count,printed = outlier_source(sites,rows,sites,secret)
        star = outlier_word(sites,sites,secret)
        assert verify_connected(count,printed) <= 21 and loss(literal_masks(printed),star) == 0
        common = [combination(code.basis,i) for i in range(code.size)]
        distance = min(min(w.bit_count() for w in common if w),min((star ^ x).bit_count() for x in common))
        m = len(common)+1
        e = F(m.bit_length(),m*m)
        reverse = F(1,m**2)*(1/e+(m-1)**2/(1-e))
        assert reverse < 1+F(1,m.bit_length())
        results.append((count,m,distance,len(printed),F(1,m*e)))
    return results


def latin_controls(rng):
    model = LatinSource(3,(((0,1),(1,1),(2,1)),),2)
    mask = literal_masks(model.rows)
    words = tuple(x for x in range(1 << model.sites) if not loss(mask,x))
    size = len(words)
    assert size == 63 and verify_connected(model.sites,model.rows) <= 35
    indices = {x:i for i,x in enumerate(words)}
    weights = [96+i%9 for i in range(size)]
    p = {w:F(weight,sum(weights)) for w,weight in zip(words,weights)}
    cap = {w:min(F(1,size),v) for w,v in p.items()}
    retained = sum(cap.values())
    q = Counter()
    left = {}
    for x in words:
        row = [model.combine(x,y) for y in words]
        assert set(row) == set(words)
        left[x] = dict(zip(words,row))
        for z in row:
            y = model.combine(x,z)
            assert left[x][y] == z
            q[z] += cap[x]*cap[y]/retained**2
    for z in words:
        assert {model.combine(x,z) for x in words} == set(words)
        missing = sum(cap[x]/retained*(1-size*cap[model.combine(x,z)]) for x in words)
        assert q[z]*(1+missing/(1-missing))/2 == 1/(2*size*retained)
    a,b = (model.encode((0,0,0),s) for s in (1,2))
    permutation = {x:left[a][left[b][x]] for x in words}
    lengths = Counter()
    while permutation:
        x = next(iter(permutation))
        length = 0
        while x in permutation:
            x = permutation.pop(x)
            length += 1
        lengths[length] += 1
    assert lengths == {2:18,3:9}
    assert sum(1/prob for prob in p.values())/size**2 < F(101,100)
    algorithm = ScoredLatinUniform(size,model.combine,model.combine,
                                   lambda gen:words[weighted_index(weights,gen)],p.__getitem__)
    samples = {algorithm.draw(rng) for _ in range(12)}
    assert samples <= indices.keys() and len(samples) > 1
    return 1 << model.sites, size**2, lengths, len(samples)


def ternary_basis(source):
    rows = []
    for equation in source.equations:
        row = [0]*source.trits
        for i,c in equation:
            row[i] = c % 3
        rows.append(row)
    pivots = []
    for col in range(source.trits):
        j = len(pivots)
        found = next((i for i in range(j,len(rows)) if rows[i][col]),None)
        if found is None:
            continue
        rows[j],rows[found] = rows[found],rows[j]
        rows[j] = [z*rows[j][col] % 3 for z in rows[j]]
        for i in range(len(rows)):
            if i != j and rows[i][col]:
                rows[i] = [(a-rows[i][col]*b) % 3 for a,b in zip(rows[i],rows[j])]
        pivots.append(col)
    basis = []
    for col in sorted(set(range(source.trits))-set(pivots)):
        v = [0]*source.trits
        v[col] = 1
        for i,pivot in enumerate(pivots):
            v[pivot] = (-rows[i][col]) % 3
        basis.append(v)
    return basis


def growing_latin_controls(rng):
    records = []
    for primary in (6,12,30,60):
        model = ternary_partition_source(primary,Random(primary))
        assert verify_connected(model.sites,model.rows) <= 36
        basis = ternary_basis(model)
        assert len(basis) >= primary//2
        def encode(coefficients):
            return tuple(sum(b[i]*c for b,c in zip(basis,coefficients)) % 3 for i in range(model.trits))
        if primary <= 12:
            d = min(sum(t != 0 for t in v) for cs in product(range(3),repeat=len(basis)) if any(cs)
                    for v in (encode(cs),))
            distance = min(2*d,primary)
        else:
            distance = None
        masks = literal_masks(model.rows)
        scores = 0
        for _ in range(32):
            words = [model.encode(encode([rng.randrange(3) for _ in basis]),rng.randrange(1,8)) for _ in range(2)]
            z = model.combine(*words)
            assert model.combine(words[0],z) == words[1]
            assert loss(masks,z) == loss(masks,words[0]) == loss(masks,words[1]) == 0
            scores += 3*len(masks)
        records.append((primary,model.sites,len(basis),distance,scores))
    assert 27*F(11,4)**5/(1 << 18) < F(1,16)
    return records


if __name__ == "__main__":
    rng = Random(492072)
    print("all free flag/report words, literal rows and hidden signs", literal_outliers())
    print("optimal adaptive query trees and executed guessing intervals", query_tree_controls())
    print("exact budgets and actual corrected reports", exact_budget_controls(rng))
    print("expanded physical source scores, registers, six-row program length and microscopic atoms", physical_controls())
    print("adaptive no-hit readouts and their surviving tags", noisy_report_posteriors())
    print("positive-distance hidden outliers with the zero-probe guide prices", distance_controls())
    print("all raw Latin words, products, relative translation cycles and corrected reports", latin_controls(rng))
    print("connected ternary/Fano prints, ternary dimensions, full distances and literal scores", growing_latin_controls(rng))
