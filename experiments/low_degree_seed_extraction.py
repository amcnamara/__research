"""Finite exact controls for extracting bounded-degree hidden Boolean seeds."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product


def parity(x):
    return x.bit_count() % 2


def gf4_product(x, y):
    out = 0
    while y:
        if y & 1:
            out ^= x
        x <<= 1
        if x & 4:
            x ^= 7
        y >>= 1
    return out


def graph_source():
    # Two independent uniform field elements and their shared product.
    return Counter(x | (y << 2) | (gf4_product(x,y) << 4)
                   for x,y in product(range(4),repeat=2))


def xor_sum(left, right):
    result = Counter()
    for x, a in left.items():
        for y, b in right.items():
            result[x ^ y] += a*b
    return result


def monomials(n, d):
    return [m for m in range(1 << n) if m.bit_count() <= d]


def truth_table(m, n):
    return sum(1 << x for x in range(1 << n) if x & m == m)


def all_phases(n, d):
    tables = [truth_table(m,n) for m in monomials(n,d)]
    current = 0
    yield current
    for i in range(1,1 << len(tables)):
        current ^= tables[(i & -i).bit_length()-1]
        yield current


def sign_average(mask, dist):
    mass = sum(dist.values())
    return Fraction(mass - 2*sum(count for x,count in dist.items() if parity(x & mask)),mass)


def exhaustive_prg_control(base):
    bias = max(abs(sign_average(a,base)) for a in range(1,64))
    assert bias == Fraction(1,4)
    # The quadratic relation detects a single summand even at small linear bias.
    def relation(x):
        return (x >> 4 ^ gf4_product(x & 3,x >> 2 & 3)) & 1
    assert all(not relation(x) for x in base)
    assert sum(relation(x) for x in range(64)) == 32
    # Full-rank four-bit projection preserves the uniform comparison measure.
    forms = (1,2,4,16)
    project = lambda x: sum(parity(x & a) << i for i,a in enumerate(forms))
    assert len({project(x) for x in range(64)}) == 16
    projected = Counter()
    for x,count in base.items():
        projected[project(x)] += count
    result = Counter({0:1})
    extrema = []
    for degree in range(1,4):
        result = xor_sum(result,projected)
        mass = sum(result.values())
        differences = [16*result[x]-mass for x in range(16)]
        counts = Counter()
        for table in all_phases(4,degree):
            delta = 2*abs(sum(w for x,w in enumerate(differences) if table >> x & 1))
            counts[delta] += 1
        maximum = Fraction(max(counts),16*mass)
        assert maximum > 0
        assert maximum ** (2**(degree-1)) <= 16**(2**(degree-1)) * bias
        extrema.append((sum(counts.values()),maximum))
    return bias,extrema


def quadratic_outputs(x):
    # The first three coordinates use disjoint products. The final two mix sites.
    b = [x >> i & 1 for i in range(6)]
    bits = [b[0]*b[1], b[2]*b[3], b[4]*b[5],
            b[1]*b[4] ^ b[0] ^ b[3], b[0]*b[5] ^ b[2]*b[4] ^ b[1]]
    return sum(v << i for i,v in enumerate(bits))


def fourier(values):
    return [sum(((-1)**parity(y & a))*v for y,v in enumerate(values))/len(values)
            for a in range(len(values))]


def pass_power_control(base):
    dist = xor_sum(base,base)
    mass = sum(dist.values())
    assert set(range(64)) - dist.keys() == {16,32,48}
    outputs = [quadratic_outputs(x) for x in range(64)]
    uniform = Counter(outputs)
    generated = Counter()
    for x,count in dist.items():
        generated[outputs[x]] += count
    errors = [sign_average(a,generated)-sign_average(a,uniform) for a in range(32)]
    eta = max(map(abs,errors))
    # Independently recover the degree of each selected output character by ANF.
    for a in range(32):
        coeffs = [parity(a & y) for y in outputs]
        for i in range(6):
            for x in range(64):
                if x >> i & 1:
                    coeffs[x] ^= coeffs[x ^ (1 << i)]
        assert all(x.bit_count() <= 2 for x,c in enumerate(coeffs) if c)
    # A weighted mixture of signed ordinary ternaries in the five visible bits.
    rows = [(7,4,2),(14,0,1),(28,24,2),(19,0,3),(25,17,1)]
    total = sum(w for _,_,w in rows)
    score = [Fraction(sum(w for m,b,w in rows if y & m != b),total) for y in range(32)]
    base_norm = sum(abs(c) for c in fourier(score))
    assert base_norm <= Fraction(7,4)
    positive_extractions = 0
    for power in range(1,10):
        values = [v**power for v in score]
        coeffs = fourier(values)
        delta = (sum(values[y]*c for y,c in generated.items())/mass
                 - sum(values[y]*c for y,c in uniform.items())/64)
        assert delta == sum(c*e for c,e in zip(coeffs,errors))
        norm = sum(map(abs,coeffs))
        assert abs(delta) <= norm*eta and norm <= base_norm**power
        for target in sorted(set(score)):
            for threshold in sorted(set(score)):
                if threshold >= target:
                    continue
                good = Fraction(sum(c for y,c in uniform.items() if score[y] >= target),64)
                if good*target**power > threshold**power + norm*eta:
                    assert any(score[y] > threshold for y in generated)
                    positive_extractions += 1
    assert positive_extractions
    return eta,positive_extractions


def fiber_control():
    outputs = [quadratic_outputs(x) for x in range(64)]
    nonempty = tight = 0
    for h in range(4):
        for masks in combinations(range(1,32),h):
            outcomes = Counter(tuple(parity(a & y) for a in masks) for y in outputs)
            for bits,count in outcomes.items():
                assert count * (1 << (2*h)) >= 64
                tight += count * (1 << (2*h)) == 64
                nonempty += 1
            if masks == tuple(1 << i for i in range(h)):
                assert outcomes[(1,)*h] * (1 << (2*h)) == 64
    return nonempty,tight


def evaluation_kernel(n, degree, sample):
    columns = monomials(n,degree)
    pivots = {}
    for i,m in enumerate(columns):
        evaluation = sum(1 << j for j,x in enumerate(sample) if x & m == m)
        polynomial = 1 << i
        while evaluation:
            j = evaluation.bit_length()-1
            if j not in pivots:
                pivots[j] = evaluation,polynomial
                break
            vector,previous = pivots[j]
            evaluation ^= vector
            polynomial ^= previous
        if not evaluation:
            return [m for k,m in enumerate(columns) if polynomial >> k & 1]
    return None


def kernel_control():
    checked = 0
    for n,d in ((3,1),(3,2),(4,2)):
        basis = monomials(n,d)
        samples = (s for k in range(len(basis)) for s in combinations(range(1 << n),k))
        if n == 4:
            samples = (tuple(v for v in basis if v != omitted) for omitted in basis)
        for sample in samples:
            poly = evaluation_kernel(n,d,sample)
            assert poly
            support = [x for x in range(1 << n) if sum(x & m == m for m in poly) % 2]
            assert not set(sample).intersection(support)
            assert len(support)*(1 << d) >= 1 << n
            checked += 1
        assert evaluation_kernel(n,d,basis) is None
    return checked


def adaptive_path_control(base):
    n = 6
    size = 1 << n
    all_seeds = (1 << size)-1
    source = xor_sum(base,base)
    scale = sum(source.values())
    difference = [source[x]-scale//size for x in range(size)]
    eta = Fraction(sum(map(abs,difference)),scale)
    # The discrepancy is supported on one affine two-flat. A quadratic sign
    # taking one sign at its origin and the other at the remaining three is sharp.
    assert eta == Fraction(3,32)
    sharp_sign = [1 if (x >> 4) == 0 else -1 for x in range(size)]
    assert sum(w*s for w,s in zip(difference,sharp_sign)) == eta*scale

    def subset(predicate):
        return sum(1 << x for x in range(size) if predicate(x))

    def anf_degree(table):
        values = [table >> x & 1 for x in range(size)]
        for i in range(n):
            for x in range(size):
                if x >> i & 1:
                    values[x] ^= values[x ^ (1 << i)]
        return max((x.bit_count() for x,v in enumerate(values) if v),default=0)

    # An invertible affine change makes each queried coordinate a dense parity.
    y = [x ^ 16 ^ (63 if parity(x ^ 16) else 0) for x in range(size)]
    assert len(set(y)) == size
    zero = [subset(lambda x,i=i: not (y[x] >> i & 1)) for i in range(n)]
    even = subset(lambda x: parity(y[x]) == 0)
    pairs = list(combinations(range(n),2))
    chain = []
    gates = []
    for j,(a,b) in enumerate(pairs):
        product_zero = zero[a] | zero[b]
        gates.append(even & product_zero)
        chain.append((gates[:-1],gates[-1:],j,False))
    chain.append((list(gates),[],len(gates),True))

    full = []
    def branch(depth,true_gates,false_gates,code):
        if depth == 3:
            full.append((true_gates,false_gates,code,not false_gates))
            return
        # The requested pair of values changes with the preceding answers.
        a,b = zero[2*depth:2*depth+2]
        if code & 1:
            a ^= all_seeds
        if code & 2:
            b ^= all_seeds
        query = a & b
        branch(depth+1,true_gates+[query],false_gates,2*code)
        branch(depth+1,true_gates,false_gates+[query],2*code+1)
    branch(0,[],[],0)

    powers = (0,1,2,5,11)
    test_weights = (1,2,1,1)
    union_counts = {0:Counter({0:1})}
    for t in range(1,max(powers)+1):
        counts = Counter()
        for mask,k in union_counts[t-1].items():
            for i,w in enumerate(test_weights):
                counts[mask | (1 << i)] += k*w
        union_counts[t] = counts
    measured = []
    for leaves in (chain,full):
        covered = marker = checks = terms = 0
        tree_errors = Counter()
        path_weight = 0
        for must_pass,must_fail,code,special in leaves:
            retained = all_seeds
            for gate in must_pass:
                retained &= gate
            leaf = retained
            expansion = [(1,retained)]
            for gate in must_fail:
                leaf &= ~gate
                expansion += [(-c,group & gate) for c,group in expansion]
            assert leaf and not leaf & covered
            covered |= leaf
            if special:
                marker |= leaf
            for x in range(size):
                assert sum(c*((group >> x) & 1) for c,group in expansion) == (leaf >> x & 1)
            path_weight += len(expansion)
            assert len(expansion) == 2**len(must_fail)
            # The visible word depends on the leaf. Its first bit is constant
            # within the leaf; its other two bits are shared quadratic functions.
            a,b = pairs[code % len(pairs)]
            second = (all_seeds ^ zero[a]) & (all_seeds ^ zero[b])
            third = second ^ zero[(code+1)%n]
            first = all_seeds if special else 0
            tests = (first,second ^ third,third,first ^ second)
            assert all(anf_degree(v) <= 2 for v in tests)
            scores = [sum(w*((v >> x) & 1) for v,w in zip(tests,test_weights))
                      for x in range(size)]
            joint = {0:all_seeds}
            for mask in range(1,1 << len(tests)):
                j = (mask & -mask).bit_length()-1
                joint[mask] = tests[j] & joint[mask ^ (1 << j)]
            for t in powers:
                denom = sum(test_weights)**t
                direct = [((leaf >> x) & 1)*scores[x]**t for x in range(size)]
                # A^t is the probability that a list of t independent weighted
                # tests all pass. Repeated tests share the same hidden word.
                rebuilt = [0]*size
                for mask,k in union_counts[t].items():
                    for c,group in expansion:
                        atom = group & joint[mask]
                        assert abs(sum(w for x,w in enumerate(difference) if atom >> x & 1)) <= scale*eta
                        for x in range(size):
                            rebuilt[x] += c*k*((atom >> x) & 1)
                        terms += 1
                assert rebuilt == direct
                err = Fraction(sum(w*v for w,v in zip(difference,direct)),scale*denom)
                assert abs(err) <= len(expansion)*eta
                tree_errors[t] += err
                checks += 1
        assert covered == all_seeds and anf_degree(marker) == 6
        assert all(abs(tree_errors[t]) <= eta*path_weight for t in powers)
        measured.append((len(leaves),path_weight,checks,terms))
    assert measured[0][1] == 2*len(pairs)+1 and measured[1][1] == 3**3
    assert marker == 1 << 16 and 16 not in source
    return measured


def native_mean_cell_control():
    """One heavy cell beats the integer budget by one, with many failure records."""
    for pairs in range(1, 10):
        clause_count = 8 * (pairs + 1)
        budget = clause_count // 8
        records = []
        for hidden_bits in product((0, 1), repeat=pairs):
            complementary = tuple(bit for value in hidden_bits for bit in (value, 1 - value))
            for flag in (0, 1):
                records.append(complementary + (1 - flag,) * 4 + (0,) * (6 * pairs + 4))
        assert all(len(record) == clause_count for record in records)
        assert Counter(map(sum, records)) == {budget - 1: 1 << pairs, budget + 3: 1 << pairs}
        passing = {record for record in records if not record[2 * pairs]}
        assert len(passing) == 1 << pairs
        assert all(sum(record) == budget - 1 for record in passing)
    return len(records), len(passing)


if __name__ == "__main__":
    base = graph_source()
    bias,cases = exhaustive_prg_control(base)
    print(f"Base bias {bias}; exhaustive 4-bit (phase count, sign error): {cases}")
    eta,positive = pass_power_control(base)
    print(f"32 quadratic output characters, maximum error {eta}; 9 pass powers, "
          f"{positive} strict extraction comparisons.")
    fibers,tight = fiber_control()
    print(f"{fibers} nonempty affine-output pin fibers; {tight} attain 2^(-2h).")
    print(f"{kernel_control()} proper sample lists gave explicit vanishing polynomials.")
    for tree,stats in zip(("First failure","Full adaptive"),adaptive_path_control(base)):
        leaves,weight,checks,terms = stats
        print(f"{tree}: {leaves} nonempty leaves, path weight {weight}, "
              f"{checks} exact powered comparisons, {terms} common-zero terms.")
    print("Native threshold cell, largest word and passing-record counts:", native_mean_cell_control())
