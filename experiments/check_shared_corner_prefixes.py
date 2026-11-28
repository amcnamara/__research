"""Compare optimal shared-cycle extensions, literal six-copy moves and native color sums."""

from collections import Counter, defaultdict
from decimal import Decimal as D, MAX_EMAX, MIN_EMIN, ROUND_CEILING, ROUND_FLOOR, localcontext
from fractions import Fraction as F
from functools import cache
from itertools import product
from random import Random

from check_affine_xor_path_evidence import direct_loss, encode
from check_stratified_prefix_particles import certified_tail_floor
from first_parity_at_an_interior_matching_prefix import formula_tables, tail_inventory
from literal_guarded_quartet_transfer import add, chain, literal_path_blocks, matrix_power, mul
from literal_interior_matching_prefix import table_sum
from reading_one_affine_path_syndrome import syndrome_word
from shared_corners_at_a_matching_prefix import CornerCycle, source


def cover(cycle, active, pins):
    packets = cycle.packets
    for size in range(len(packets)+1):
        for removed in product(range(2), repeat=len(packets)):
            if sum(removed) != size:
                continue
            desired = dict(pins)
            consistent = True
            for p, u, deleted in zip(packets, active, removed):
                if u and not deleted:
                    for z, value in zip((p.left, p.right), p.demand):
                        consistent &= desired.setdefault(z, value) == value
            if consistent:
                return size


def transfer_checks(rng):
    optima = covers = 0
    for trial in range(10):
        g = 3
        rows = list(source([tuple(rng.randrange(2) for _ in range(2)) for _ in range(g)],
                           [rng.randrange(2) for _ in range(g)]))
        permutation = list(range(1, 3*g+1))
        rng.shuffle(permutation)
        rows = [tuple((1 if v > 0 else -1)*permutation[abs(v)-1] for v in r) for r in rows]
        rng.shuffle(rows)
        cycle = CornerCycle(rows)
        names = sorted(cycle.names)
        all_words = [dict(zip(names, bits)) for bits in product(range(2), repeat=len(names))]
        actual = [(word, direct_loss(rows, word)) for word in all_words]
        for _ in range(64):
            pins = {v: rng.randrange(2) for v in names if rng.randrange(3)}
            value, full = cycle.minimum(pins)
            brute = min(c for word, c in actual if pins.items() <= word.items())
            assert value == brute == direct_loss(rows, full) and pins.items() <= full.items()
            optima += 1
        for active in product(range(2), repeat=g):
            for fixed in ({}, {cycle.packets[0].left: 0}, {cycle.packets[1].right: 1}):
                boundary = fixed | {p.terminal: p.preferred^u for p, u in zip(cycle.packets, active)}
                assert cycle.minimum(boundary)[0] == cover(cycle, active, fixed)
                covers += 1
        assert Counter(cycle.ordered(False)) == Counter(cycle.ordered(True)) == Counter(rows)
    for g in (6, 12, 24):
        for demand, target in (((0, 1), g//2), ((1, 1), 0)):
            cycle = CornerCycle(source([demand]*g))
            assert cycle.minimum({p.terminal: 1-p.preferred for p in cycle.packets})[0] == target
            for grouped in (False, True):
                inst, cut = cycle.instance(grouped)
                assert 60*cut == len(inst.clauses) and 4*inst.cut == 3*len(inst.clauses)
                assert len(inst.old) == 1536*g and inst.repeats == 191
                crossings = tail_inventory(inst.clauses, cut).crossing
                seen = {abs(v) for row in inst.old[:2*g] for v in row}
                assert set(map(abs, crossings)) == seen | {inst.switch}
                assert all(p.terminal in crossings for p in cycle.packets if p.terminal in seen)
    return optima, covers


def packet_prices():
    checks = 0
    max_distance = [0, 0]
    for demand, pref, pair, y, rotation in product(product(range(2), repeat=2), range(2),
                                                   product(range(2), repeat=2), range(2), range(3)):
        if y and pair == demand:
            continue
        rows = [(1 if pref else -1, 2*(1-2*a), 3*(1-2*b))
                for a, b in product(range(2), repeat=2) if (a, b) != demand]
        rows = [r[rotation:]+r[:rotation] for r in rows]
        def guards(terminal, helpers):
            bits = {1: terminal, 2: pair[0], 3: pair[1]}
            out = []
            for row, h in zip(rows, helpers):
                a, b, c = [bits[abs(v)]^(v < 0) for v in row]
                out.extend(syndrome_word([(1, 2, 3)], code) for code in (1-y+2*a+4*h, 1-h+2*b+4*c))
            return out
        before = 1-pref if y else pref
        after = 1-before
        bits = {1: after, 2: pair[0], 3: pair[1]}
        original_bits = bits | {1: before}
        false_rows = [j for j, row in enumerate(rows)
                      if not any(original_bits[abs(v)] == (v > 0) for v in row)]
        if y:
            assert len(false_rows) == 1
        for helpers in product(range(2), repeat=3):
            repaired = list(helpers) if y else [0, 0, 0]
            if y:
                j = false_rows[0]
                lit = rows[j][0]
                repaired[j] = int(bits[abs(lit)] == (lit < 0))
            target = guards(after, repaired)
            origin = guards(before, helpers)
            saved = 6*sum(a.bit_count()-b.bit_count() for a, b in zip(origin, target))+(1-2*y)
            distance = 1+6*sum((a^b).bit_count() for a, b in zip(origin, target))
            assert saved >= (23 if y else 1) and distance <= (97 if y else 145)
            max_distance[y] = max(max_distance[y], distance)
            checks += 1
    assert 4*F(1,1 << (89*23)) == F(1,1 << 2045)
    return checks, max_distance


def literal_moves(grouped, rng):
    cycle = CornerCycle(source([(0, 1)]*3))
    inst, early = cycle.instance(grouped)
    matched = inst.clauses[:early]
    boundary = 42*early
    p = cycle.packets[0]
    names = {abs(v) for r in matched for v in r}
    helpers = {inst.switch+j+1 for j, r in enumerate(inst.old[:6]) if any(abs(v) == p.terminal for v in r)}
    local = {p.terminal} | (helpers if grouped else set())
    touched = defaultdict(set)
    for j, r in enumerate(matched):
        for pos, lit in enumerate(r):
            if abs(lit) in local:
                for label in range(1, 8):
                    if label & (1 << pos):
                        touched[abs(lit)].update(range(42*j+6*(label-1), 42*j+6*label))
    def encode_rows(rows, word):
        return b"".join(local_code[tuple(word[abs(v)]^(v < 0) for v in row)] for row in rows)
    local_code = {b: bytes((encode([(1, 2, 3)], dict(enumerate(b, 1))) >> j) & 1
                           for j in range(7) for _ in range(6)) for b in product(range(2), repeat=3)}
    table_count = moves = extensions = 0
    sizes = set()
    for y in (0, 1):
        initial = {name: rng.randrange(2) for name in names}
        initial[inst.switch] = y
        initial[p.terminal] = int(grouped and y)
        initial[p.left] = 1 if grouped else initial.get(p.left, 1)
        initial[p.right] = 1 if grouped else initial.get(p.right, 1)
        initial = {v: b for v, b in initial.items() if v in names}
        if grouped:
            initial.update({h: 1 for h in helpers})
        word = bytearray(42*len(inst.clauses))
        word[:boundary] = encode_rows(matched, initial)
        for scope, allowed in formula_tables(inst.clauses):
            if max(scope) >= boundary:
                possible = [z for z in allowed if all(i >= boundary or word[i] == b for i, b in zip(scope, z))]
                for i, b in zip(scope, rng.choice(possible)):
                    word[i] = b
            assert tuple(word[i] for i in scope) in allowed
            if min(scope) < boundary <= max(scope):
                j, label = divmod(max(scope)//6, 7)
                variable = abs(inst.clauses[j][{0: 0, 1: 1, 3: 2}[label]])
                if variable == p.terminal:
                    touched[variable].add(max(scope))
            table_count += 1
        changed = initial | {p.terminal: 1-initial[p.terminal]}
        if grouped and y:
            bad = [j for j, r in enumerate(inst.old[:6]) if any(abs(v) == p.terminal for v in r)
                   and not any(initial[abs(v)] == (v > 0) for v in r)]
            assert len(bad) == 1
            changed[inst.switch+bad[0]+1] = 0
        sites = set()
        for v in local:
            if initial[v] != changed[v]:
                sites.symmetric_difference_update(touched[v])
        before = sum(word)
        for i in sites:
            word[i] ^= 1
        assert word[:boundary] == encode_rows(matched, changed)
        delta = direct_loss(matched, initial)-direct_loss(matched, changed)
        assert before-sum(word) == 24*delta+(-1 if grouped and y else 1)
        assert len(sites) <= (97 if grouped else 49)
        if grouped and y:
            assert delta >= 1
        value, full = cycle.extend(inst, early, initial)
        assert value == direct_loss(cycle.ordered(grouped), full)
        assert direct_loss(inst.old[inst.core:], full) == 0 and initial.items() <= full.items()
        extended = encode_rows(inst.clauses, full)
        assert extended[:boundary] == encode_rows(matched, initial)
        assert extended[:42*inst.cut:2] == extended[1:42*inst.cut:2]
        for scope, allowed in formula_tables(inst.clauses):
            assert tuple(word[i] for i in scope) in allowed
            assert tuple(extended[i] for i in scope) in allowed
            table_count += 2
        sizes.add(len(sites))
        moves += 1
        extensions += 1
    return table_count, moves, extensions, sorted(sizes)


def microscopic(cycle, grouped, rounding):
    inst, cut = cycle.instance(grouped)
    count = (cut-len(inst.old)//32)//2
    rows = inst.old[:count]
    names = sorted({abs(v) for r in rows for v in r})
    tail = tail_inventory(inst.clauses, cut)
    k, a = 42*len(inst.clauses), 180000
    answer = {}
    with localcontext() as ctx:
        ctx.prec, ctx.Emax, ctx.Emin, ctx.rounding = 90, MAX_EMAX, MIN_EMIN, rounding
        for closed, phase in product((False, True), (0, 1)):
            parity, ending = literal_path_blocks(k, 24, a, 4, phase, closed)
            six = [matrix_power(field, 6) for field in parity]
            @cache
            def clause(code):
                syndrome = syndrome_word([(1, 2, 3)], code)
                return chain([six[(syndrome >> j) & 1] for j in range(7)])
            @cache
            def guarded(y, u, v, w):
                return add(*(mul(clause(1-y+2*u+4*h), clause(1-h+2*v+4*w)) for h in (0, 1)))
            types = ((7*tail.triples, ((0, 0, 0), (1, 1, 1))),
                     (4*tail.triples, ((0, 0, 1), (0, 1, 0), (1, 0, 0), (1, 1, 1))),
                     (tail.agreements, ((0, 0), (1, 1))), (tail.oppositions, ((0, 1), (1, 0))),
                     (tail.unused, ((0,), (1,))))
            common = chain([matrix_power(table_sum(parity, words), n) for n, words in types]+[ending])
            for y in (0, 1):
                masses = [D(0), D(0)]
                calibration = matrix_power(clause(7*y), len(inst.old)//32)
                for bits in product(range(2), repeat=len(names)):
                    pins = dict(zip(names, bits))
                    value, _ = cycle.minimum(pins)
                    word = pins | {inst.switch: y}
                    cells = [guarded(y, *(word[abs(v)]^(v < 0) for v in r)) for r in rows]
                    forced = [parity[int(word[abs(v)] == (v < 0))] for v in tail.crossing]
                    matrix = chain([calibration]+cells+forced+[common])
                    passes = 16*value < 6*len(cycle.packets)
                    masses[passes] += sum(row[i] for i, row in enumerate(matrix))
                answer[closed, phase, y] = masses
    return answer, k, (21*24*k+k+2)*a+1


def native_checks():
    logs = []
    for grouped in (False, True):
        cycle = CornerCycle(source([(0, 1)]*3))
        lo, edges, letters = microscopic(cycle, grouped, ROUND_FLOOR)
        hi, k, n = microscopic(cycle, grouped, ROUND_CEILING)
        assert (edges, letters) == (k, n)
        with localcontext() as ctx:
            ctx.prec, ctx.Emax, ctx.Emin = 110, MAX_EMAX, MIN_EMIN
            for key in lo:
                assert all(0 < a <= b < a*(1+D('1e-60')) for a, b in zip(lo[key], hi[key]))
            inst, early = cycle.instance(grouped)
            rows = inst.old[:6]
            names = sorted({abs(v) for row in rows for v in row})
            tail = tail_inventory(inst.clauses, early)
            lam = (D(2559)/2560)**180000
            for phase, y in product((0, 1), repeat=2):
                p = 2*lam/(1+lam)**2 if phase else lam/(1+lam)
                marker = (1-2*p)**24
                q = (1-marker)/(1+marker)
                direct = [D(0), D(0)]
                for bits in product(range(2), repeat=len(names)):
                    pins = dict(zip(names, bits))
                    weight = q**tail.forced_ones(pins | {inst.switch: y})
                    for row in rows:
                        a, b, c = [pins[abs(v)]^(v < 0) for v in row]
                        weight *= sum(q**(24*(int(y and not (a or h))+int(h and not (b or c))))
                                      for h in (0, 1))
                    direct[16*cycle.minimum(pins)[0] < 18] += weight
                closed = lo[True, phase, y]
                for a, b in zip(closed, direct):
                    assert abs((a/sum(closed))/(b/sum(direct))-1) < D('1e-60')
            for y in (0, 1):
                ctx.rounding = ROUND_FLOOR
                lower = [sum(lo[False, b, y][i] for b in (0, 1)) for i in (0, 1)]
                ctx.rounding = ROUND_CEILING
                upper = [sum(hi[False, b, y][i] for b in (0, 1)) for i in (0, 1)]
                # In the grouped switch-one and switch-zero controls, report
                # the failure tail. For the bridge order report feasible passage.
                if grouped:
                    lower.reverse()
                    upper.reverse()
                logs.append(certified_tail_floor(lower, upper, 1))
    return edges, letters, logs


if __name__ == "__main__":
    rng = Random(653099)
    print("Pinned exact optima and independently enumerated cover problems", transfer_checks(rng), flush=True)
    print("Signed helper resets and maximum observed six-copy distance", packet_prices(), flush=True)
    for grouped in (False, True):
        print("Native table checks, full flips, extensions and edit supports", grouped,
              literal_moves(grouped, rng), flush=True)
    print("Native parities, private letters and conditional base-two floors", native_checks(), flush=True)
