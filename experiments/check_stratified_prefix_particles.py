"""Literal cuts, ancestral loss tails, native color transfers and recombination controls."""

from collections import Counter, defaultdict
from decimal import Decimal as D, MAX_EMAX, MIN_EMIN, ROUND_CEILING, ROUND_FLOOR, localcontext
from fractions import Fraction as F
from itertools import product
from math import comb
from random import Random

from check_affine_xor_path_evidence import direct_loss, encode
from first_parity_at_an_interior_matching_prefix import formula_tables, tail_inventory, variable_components
from reading_one_affine_path_syndrome import loss
from stratified_particles_at_a_matching_prefix import (
    early_matching_prefix, native_ancestor_histogram, particle_source, prepare_corner_first_extension,
    recombine_seen_values,
)


def source_and_cuts():
    g = 3
    rows = particle_source(g)
    for word in range(1 << (4*g)):
        ones = (word & ((1 << g)-1)).bit_count()
        assert loss(rows, word) == loss(rows[:2*g], word)+ones
    for g in (3, 8, 16, 32):
        rows = particle_source(g)
        assert len(set(tuple(sorted(row)) for row in rows)) == 6*g
        assert all(len(set(map(abs, row))) == 3 for row in rows)
        assert max(Counter(abs(v) for row in rows for v in row).values()) == 6
        assert len(variable_components(rows)) == 1
        assert loss(rows, ((1 << g)-1) << g) == 0
        inst, early = early_matching_prefix(g)
        m, t = len(inst.old), len(inst.clauses)
        assert (m, t, inst.repeats, inst.core) == (1536*g, 3120*g, 191, 1146*g)
        assert early == 50*g and 4*inst.cut == 3*t
        first, last = (tail_inventory(inst.clauses, p) for p in (early, inst.cut))
        assert Counter(first.crossing) == Counter([-inst.switch, *range(1, 2*g+1)])
        assert Counter(last.crossing) == Counter([-inst.switch, 1])
        # Count all six-copy path edges in the tail, including each crossing endpoint.
        for tail in (first, last):
            assert (21+12)*tail.triples+2*(tail.agreements+tail.oppositions)+len(tail.crossing)+tail.unused == 42*tail.triples
        assert F(42*t, 200)+1150*g+1-89*(24*48*g-2) < -64*m
    return 1 << 12, 4


def local_edit_controls(g, rng):
    inst, early = early_matching_prefix(g)
    boundary = 42*early
    touched = defaultdict(set)
    for i, row in enumerate(inst.clauses[:early]):
        for position, lit in enumerate(row):
            if 1 <= lit <= 2*g:
                for label in range(1, 8):
                    if label >> position & 1:
                        touched[lit].update(range(42*i+6*(label-1), 42*i+6*label))
    prefix_sites = set.union(*touched.values())
    local_words = [bytes((encode([(1, 2, 3)], {j+1: b for j, b in enumerate(bits)}) >> k) & 1
                         for k in range(7) for _ in range(6)) for bits in product((0, 1), repeat=3)]
    flips = tables = 0
    changes = set()
    for y in (0, 1):
        x = {inst.switch: y}
        x.update({i: 0 for i in range(1, 2*g+1)})
        x.update({inst.switch+i+1: (i+y) % 2 for i in range(g)})
        before = direct_loss(inst.clauses[:early], x)
        raw = bytearray(42*len(inst.clauses))
        for i, row in enumerate(inst.clauses[:early]):
            bits = [int(x[abs(v)]) ^ (v < 0) for v in row]
            raw[42*i:42*(i+1)] = local_words[4*bits[0]+2*bits[1]+bits[2]]
        crossing, depend = {}, {}
        for scope, allowed in formula_tables(inst.clauses):
            if min(scope) < boundary <= max(scope):
                tail = max(scope)
                index, label = divmod(tail//6, 7)
                position = {0: 0, 1: 1, 3: 2}[label]
                lit = inst.clauses[index][position]
                if lit in touched:
                    crossing[lit] = tail
                    depend[tail] = scope, allowed
            if max(scope) >= boundary:
                compatible = [z for z in allowed if all(i >= boundary or raw[i] == b for i, b in zip(scope, z))]
                for i, b in zip(scope, rng.choice(compatible)):
                    raw[i] = b
            assert tuple(raw[i] for i in scope) in allowed
            for i in scope:
                if i in prefix_sites:
                    depend[i] = scope, allowed
            tables += 1
        assert set(crossing) == set(range(1, 2*g+1))
        for name, sites in touched.items():
            edits = sites | {crossing[name]}
            assert len(edits) == (25 if name <= g else 49)
            assert raw[crossing[name]] == 1
            assert all(i ^ 1 in sites for i in sites)
            for i in edits:
                raw[i] ^= 1
            for i in edits:
                if i in depend:
                    scope, allowed = depend[i]
                    assert tuple(raw[j] for j in scope) in allowed
                else:
                    # Unused check-side copies have only their printed matching partner.
                    assert i < boundary and i % 2 == 1
            after = direct_loss(inst.clauses[:early], x | {name: 1})
            saved = sum(1-2*raw[i] for i in edits)
            assert saved == 1+24*(before-after) and saved >= 1
            changes.add((name <= g, saved))
            for i in edits:
                raw[i] ^= 1
            flips += 1
    assert {(True, 1), (True, 25), (False, 25)} <= changes
    return tables, flips


def scalar_histograms(g, q, y):
    """Independent closed-chart sum on the v-cycle with x counted by a polynomial."""
    result = [0]*(g+1)
    for v in product((0, 1), repeat=g):
        poly = [1]
        for i, current in enumerate(v):
            following = v[(i+1) % g]
            choices = []
            for x in (1, 0):
                weight = 0
                for helper in (0, 1):
                    failed = int(y and not (x or helper))+int(helper and not (current or following))
                    weight += q**(24*failed+1-x+1-current)
                choices.append(weight)
            poly = [a*choices[0]+b*choices[1] for a, b in zip(poly+[0], [0]+poly)]
        result = [a+b for a, b in zip(result, poly)]
    return result


def rational_prefixes():
    g = 3
    inst, early = early_matching_prefix(g)
    tail = tail_inventory(inst.clauses, early)
    cases = 0
    for y, q in product((0, 1), (F(2, 5), F(1, 2**89))):
        masses = Counter()
        for word in range(1 << (3*g)):
            x = {i+1: (word >> i) & 1 for i in range(2*g)}
            x[inst.switch] = y
            x.update({inst.switch+j+1: (word >> (2*g+j)) & 1 for j in range(g)})
            violations = direct_loss(inst.clauses[:early], x)-48*g*(1-y)
            weight = q**(24*violations+tail.forced_ones(x)-y)
            bank = word & ((1 << g)-1)
            masses[bank] += weight
            cases += 1
        by_zeros = [sum(w for bank, w in masses.items() if g-bank.bit_count() == h) for h in range(g+1)]
        assert by_zeros == scalar_histograms(g, q, y)
        for i in range(g):
            for prefix in range(1 << i):
                low, high = [sum(w for bank, w in masses.items()
                                 if bank % (1 << i) == prefix and (bank >> i) & 1 == bit)
                             for bit in (0, 1)]
                assert q**25 <= low/high <= q
                if not y:
                    assert low == q*high
            for keep in range(1 << g):
                if (keep >> i) & 1:
                    continue
                for pinned in {bank & keep for bank in masses}:
                    value = [sum(w for bank, w in masses.items()
                                 if bank & keep == pinned and (bank >> i) & 1 == bit)
                             for bit in (0, 1)]
                    assert value[0] <= q*value[1]
    return cases


def certified_tail_floor(lower, upper, needed):
    with localcontext() as ctx:
        ctx.rounding = ROUND_CEILING
        total_hi, tail_hi = sum(upper), sum(upper[needed:])
        ctx.rounding = ROUND_FLOOR
        total_lo, tail_lo = sum(lower), sum(lower[needed:])
        p_lo = tail_lo/total_hi
        ctx.rounding = ROUND_CEILING
        p_hi = tail_hi/total_lo
        n = -int(p_hi.ln()/D(2).ln())+1
        assert p_hi*D(1 << (n-1)) < 1
        ctx.rounding = ROUND_FLOOR
        assert p_lo*D(1 << n) > 1
        return -n


def native_controls():
    g = 8
    lo, edges, letters = native_ancestor_histogram(g, ROUND_FLOOR)
    hi, same_edges, same_letters = native_ancestor_histogram(g, ROUND_CEILING)
    assert edges == same_edges == 1048320 and letters == same_letters == 95292288360001
    floors, full = [], []
    with localcontext() as ctx:
        ctx.prec, ctx.Emax, ctx.Emin = 110, MAX_EMAX, MIN_EMIN
        lam = (D(2559)/2560)**180000
        for phase, y in product((0, 1), repeat=2):
            p = 2*lam/(1+lam)**2 if phase else lam/(1+lam)
            t = (1-2*p)**24
            reference = scalar_histograms(g, (1-t)/(1+t), y)
            for closed in (False, True):
                key = closed, phase, y
                assert all(0 < l <= u < l*(1+D('1e-60')) for l, u in zip(lo[key], hi[key]))
                if closed:
                    exact = [v/sum(reference) for v in reference]
                    for k, ref in enumerate(exact):
                        assert abs((lo[key][k]/sum(hi[key]))/ref-1) < D('1e-60')
                else:
                    floors.append(certified_tail_floor(lo[key], hi[key], 4))
        for y in (0, 1):
            ctx.rounding = ROUND_FLOOR
            lower = [a+b for a, b in zip(lo[False, 0, y], lo[False, 1, y])]
            ctx.rounding = ROUND_CEILING
            upper = [a+b for a, b in zip(hi[False, 0, y], hi[False, 1, y])]
            full.append(certified_tail_floor(lower, upper, 4))
        assert max(floors+full) < -43*g
    return edges, letters, 2*2*2*(g+1), floors, full


def ancestor_edits_and_recombination():
    g = 8
    full = (1 << g)-1
    tested = 0
    for x in range(1 << g):
        for budget in range(g+1):
            best = max(0, x.bit_count()-budget)
            possible = any((x ^ edited).bit_count() <= budget and edited.bit_count() < 3*g//8
                           for edited in range(1 << g))
            assert possible == (best < 3*g//8)
            tested += 1
    particles = [(full ^ (1 << i), 1 << i) for i in range(g)]
    assert recombine_seen_values(particles[:-1], g) is None
    witness = recombine_seen_values(particles, g)
    assert all(x.bit_count() >= 3*g//8 for x, _ in particles)
    assert witness is not None and loss(particle_source(g), witness) == 0
    for g in range(8, 257, 8):
        q = F(1, 2**88)
        for edits in (0, g//8):
            needed = 5*g//8+1-edits
            tail = sum(comb(g, j)*q**j*(1-q)**(g-j) for j in range(needed, g+1))
            assert tail <= F(1, 2**((54 if edits == 0 else 43)*g))
    return tested, len(particles)


def reordered_paths(rng):
    g = 8
    inst, cut, extend = prepare_corner_first_extension(g)
    original, original_cut = early_matching_prefix(g)
    assert (cut, inst.cut, len(inst.clauses)) == (original_cut, original.cut, len(original.clauses))
    assert Counter(inst.old) == Counter(original.old)
    old_rows = inst.old[:6*g]
    seen = sorted({abs(lit) for row in inst.old[:g] for lit in row})
    assert len(seen) == 3*g//4 and all(not g < name <= 2*g for name in seen)
    local = {bits: bytes((encode([(1, 2, 3)], dict(enumerate(bits, 1))) >> k) & 1
                         for k in range(7) for _ in range(6)) for bits in product((0, 1), repeat=3)}

    def printed(clauses, values):
        return b"".join(local[tuple(values[abs(lit)] ^ (lit < 0) for lit in row)] for row in clauses)

    samples = []
    cases = 0
    for y, values in product((0, 1), range(1 << len(seen))):
        prefix = {v: (values >> j) & 1 for j, v in enumerate(seen)}
        prefix[inst.switch] = y
        prefix.update({inst.switch+j+1: rng.randrange(2) for j in range(g)})
        full = extend(prefix)
        assert all(full[k] == v for k, v in prefix.items())
        assert direct_loss(old_rows, full) == sum(full[i+1] for i in range(g//4)) <= g//4
        assert direct_loss(inst.old[inst.core:], full) == 0
        if values in (0, (1 << len(seen))-1):
            raw = printed(inst.clauses, full)
            assert raw[:42*cut] == printed(inst.clauses[:cut], prefix)
            assert raw[:42*inst.cut:2] == raw[1:42*inst.cut:2]
            samples.append(raw)
        cases += 1
    checks = 0
    for scope, allowed in formula_tables(inst.clauses):
        for raw in samples:
            assert tuple(raw[j] for j in scope) in allowed
            checks += 1
    return cases, len(samples), checks


if __name__ == "__main__":
    rng = Random(5073)
    print("Native source words and padded cut inventories:", source_and_cuts(), flush=True)
    print("Literal formula tables and parity-word involutions:", local_edit_controls(8, rng), flush=True)
    print("Rational switch-stratified prefix masses:", rational_prefixes(), flush=True)
    print("Physical path edges, private letters, mass enclosures and log2 tail floors:",
          native_controls(), flush=True)
    print("Edit budgets and independently recombined parents:", ancestor_edits_and_recombination(), flush=True)
    print("Corner-first ancestors, complete parity extensions and literal checks:", reordered_paths(rng), flush=True)
