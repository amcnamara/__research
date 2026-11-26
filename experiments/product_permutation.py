"""Exact one-probe solver and independent finite tests for a permutation channel."""
from itertools import combinations, product
from random import Random


def parity(x):
    return x.bit_count() & 1


def cycles(successor):
    unused = set(range(len(successor)))
    result = []
    while unused:
        start = min(unused)
        sites = []
        j = start
        while j in unused:
            sites.append(j)
            unused.remove(j)
            j = successor[j]
        assert j == start and len(sites) >= 2
        result.append(sites)
    return result


def subsets_of_size(indices, bound):
    for size in range(bound + 1):
        for subset in combinations(indices, size):
            yield sum(1 << i for i in subset)


def f_values(C, a, y):
    return [((a >> i) & 1) ^ parity(row & y) for i, row in enumerate(C)]


def complete(successor, groups, C, a, y, starts):
    """Construct x from y, using supplied anchor bits on saturated cycles."""
    f = f_values(C, a, y)
    x = 0
    for group in groups:
        reset = next((i for i in group if not (y >> i) & 1), None)
        if reset is None:
            if sum(f[i] for i in group) % 2:
                return None
            start, state = group[0], starts >> group[0] & 1
        else:
            start, state = successor[reset], f[reset]
        i = start
        for _ in group:
            x |= state << i
            state = f[i] ^ (state & (y >> i & 1))
            i = successor[i]
        assert state == (x >> start & 1)
    return x


def toggle(polynomial, mask):
    if mask in polynomial:
        polynomial.remove(mask)
    else:
        polynomial.add(mask)


def solve(successor, C, a, p, q, b):
    """Normalized equations x_succ(i)=y_i*x_i+a_i+(Cy)_i."""
    n = len(C)
    groups = cycles(successor)
    masks = [sum(1 << i for i in group) for group in groups]
    polynomial = {0} if b == 0 else set()
    for i in range(n):
        if q >> i & 1:
            toggle(polynomial, 1 << i)
    for group in groups:
        width = len(group)
        for d, target in enumerate(group):
            if not (p >> target) & 1:
                continue
            interval = 0
            for t in range(1, width + 1):
                i = group[(d-t) % width]
                if a >> i & 1:
                    toggle(polynomial, interval)
                for j in range(n):
                    if C[i] >> j & 1:
                        toggle(polynomial, interval | (1 << j))
                interval |= 1 << i
    surviving = [m for m in polynomial if all(m & s != s for s in masks)]
    if surviving:
        y = min(surviving, key=int.bit_count)
        x = complete(successor, groups, C, a, y, 0)
        assert x is not None and parity((x & p) ^ (y & q)) == b
        return x, y
    # After the downset is exhausted a single saturated cycle suffices.
    for j, group in enumerate(groups):
        selected = masks[j]
        other = [i for i in range(n) if not selected >> i & 1]
        for extra in subsets_of_size(other, 2):
            y = selected | extra
            if any(k != j and y & m == m for k, m in enumerate(masks)):
                continue
            for starts in (0, 1 << group[0]):
                x = complete(successor, groups, C, a, y, starts)
                if x is not None and parity((p & x) ^ (q & y)) == b:
                    return x, y
    return None


def matching(options):
    owners = {}
    def augment(j, seen):
        for dest in options[j]:
            if dest in seen:
                continue
            seen.add(dest)
            if dest not in owners or augment(owners[dest], seen):
                owners[dest] = j
                return True
        return False
    if not all(augment(j, set()) for j in range(len(options))):
        return None
    return owners


def recognize(B, C):
    n = len(B)
    options = []
    for j in range(n):
        choices = {}
        for d in (1, 2, 3):
            column = sum(parity(d & ((B[i] >> j & 1) | ((C[i] >> j & 1) << 1))) << i
                         for i in range(n) if i != j)
            if column.bit_count() == 1:
                choices[column.bit_length() - 1] = d
        options.append(choices)
    owners = matching(options)
    if owners is None:
        return None
    succ = [owners[i] for i in range(n)]
    basis = [None] * n
    for dest, j in owners.items():
        d = options[j][dest]
        basis[j] = d, (1 if d != 1 else 2)
    return succ, basis


def solve_uncoded(B, C, a, p, q, b):
    chart = recognize(B, C)
    if chart is None:
        raise ValueError('no fixed-point-free permutation channel')
    succ, basis = chart
    n = len(B)
    free_rows, shift = [], 0
    for i in range(n):
        coeffs = [(B[i] >> j & 1) | ((C[i] >> j & 1) << 1) for j in range(n)]
        d, e = basis[i]
        shift |= (parity(d & coeffs[i]) ^ (d == 3)) << i
        row = sum(parity(basis[j][1] & coeffs[j]) << j for j in range(n))
        free_rows.append(row ^ ((e == 3) << i))
    a ^= sum(parity(row & shift) << i for i, row in enumerate(free_rows))
    covectors = [(p >> j & 1) | ((q >> j & 1) << 1) for j in range(n)]
    raw_p = sum(parity(d & v) << j for j, ((d, e), v) in enumerate(zip(basis, covectors)))
    raw_q = sum(parity(e & v) << j for j, ((d, e), v) in enumerate(zip(basis, covectors)))
    output = solve(succ, free_rows, a, raw_p, raw_q, b ^ parity(raw_q & shift))
    if output is None:
        return None
    x, y = output
    y ^= shift
    result = [((d if x >> j & 1 else 0) ^ (e if y >> j & 1 else 0))
              for j, (d, e) in enumerate(basis)]
    return (sum((v & 1) << j for j, v in enumerate(result)),
            sum((v >> 1) << j for j, v in enumerate(result)))


def recognition_checks():
    rng = Random(170)
    accepted = total = 0
    for n in (2, 3, 4):
        for _ in range(48):
            B, C = [[rng.randrange(1 << n) for i in range(n)] for part in range(2)]
            chart = recognize(B, C)
            valid = False
            for directions in product((1, 2, 3), repeat=n):
                cols = [sum(parity(d & ((B[i] >> j & 1) | ((C[i] >> j & 1) << 1))) << i
                            for i in range(n) if i != j) for j, d in enumerate(directions)]
                if all(c.bit_count() == 1 for c in cols) and len(set(cols)) == n:
                    valid = True
                    break
            assert valid == (chart is not None)
            total += 1
            if not valid:
                continue
            accepted += 1
            a, p, q = [rng.randrange(1 << n) for t in range(3)]
            fibers = [(x, y) for x, y in product(range(1 << n), repeat=2)
                      if (x & y) ^ sum(parity((B[i] & x) ^ (C[i] & y)) << i
                                       for i in range(n)) == a]
            for b in range(2):
                found = solve_uncoded(B, C, a, p, q, b)
                possible = [(x,y) for x,y in fibers if parity((p & x) ^ (q & y)) == b]
                assert (found in possible if found is not None else not possible)
    return total, accepted


def exhaustive_fibers(successor, C):
    n = len(C)
    result = [[] for a in range(1 << n)]
    for x, y in product(range(1 << n), repeat=2):
        a = sum(((x >> j & 1) ^ ((x >> i & 1) & (y >> i & 1)) ^ parity(C[i] & y)) << i
                for i, j in enumerate(successor))
        result[a].append((x, y))
    return result


def universal_selectors(successor):
    n = len(successor)
    groups = cycles(successor)
    masks = [sum(1 << i for i in group) for group in groups]
    sel = set()
    for group, full in zip(groups, masks):
        for offset in range(len(group)):
            interval = 0
            for length in range(len(group)):
                for extra in [0] + [1 << i for i in range(n)]:
                    y = interval | extra
                    if all(y & m != m for m in masks):
                        sel.add(y)
                interval |= 1 << group[(offset + length) % len(group)]
        for extra in subsets_of_size([i for i in range(n) if not (full >> i) & 1], 2):
            y = full | extra
            if all(m == full or y & m != m for m in masks):
                sel.add(y)
    return sel


def rank(words):
    pivots = {}
    for word in words:
        while word:
            p = word.bit_length()
            if p in pivots:
                word ^= pivots[p]
            else:
                pivots[p] = word
                break
    return len(pivots)


def span_checks():
    rng = Random(961)
    cases = 0
    for successor in ([1, 0, 3, 2], [1, 0, 3, 2, 5, 4], [1, 2, 0, 4, 5, 3],
                      [1, 2, 3, 4, 5, 0], [1, 2, 0, 4, 5, 6, 3]):
        n = len(successor)
        sel = universal_selectors(successor)
        for iteration in range(8):
            C = [rng.randrange(1 << n) for _ in range(n)]
            fibers = exhaustive_fibers(successor, C)
            for a, fiber in enumerate(fibers):
                all_words = [(1 << (2*n)) | x | (y << n) for x, y in fiber]
                small = [z for z, (_, y) in zip(all_words, fiber) if y in sel]
                assert rank(small) == rank(all_words)
                cases += 1
    successor = [1, 0, 3, 2]
    C = [13, 6, 14, 15]
    fibers = exhaustive_fibers(successor, C)
    assert len(fibers[10]) == 17
    assert all(not parity((x | y << 4) & 63) for x, y in fibers[10])
    assert all(any(C[i] >> j & 1 for i in range(4) if i not in (j, successor[j]))
               for j in range(4))
    return cases


def rank_one_chart(B, C):
    n = len(B)
    choices = []
    trials = {0}
    for j in range(n):
        possible = []
        for d in (1, 2, 3):
            v = sum(parity(d & ((B[i] >> j & 1) | ((C[i] >> j & 1) << 1))) << i
                    for i in range(n) if i != j)
            for dest in range(n):
                if dest == j:
                    continue
                for diag in (0, 1):
                    err = v ^ (1 << dest) ^ (diag << j)
                    trials.add(err)
                    possible.append((dest, d, diag, err))
        choices.append(possible)
    for u in sorted(trials):
        options = [{i: (d, diag, e) for i,d,diag,e in site if e in (0, u)}
                   for site in choices]
        owners = matching(options)
        if owners is not None:
            return owners, [options[j][i] for i,j in sorted(owners.items())]
    return None


def distance_checks():
    rng = Random(791)
    n = 6
    strict = 0
    for _ in range(32):
        succ = [1, 0, 3, 2, 5, 4]
        U, V = [rng.randrange(1, 1 << n) for _ in range(2)]
        B = [(1 << succ[i]) ^ (V if U >> i & 1 else 0) for i in range(n)]
        C = [rng.randrange(1 << n) for i in range(n)]
        proof = rank_one_chart(B, C)
        assert proof is not None
        owners, columns = proof
        errors = []
        for i, (d, diag, err) in enumerate(columns):
            j = owners[i]
            v = sum(parity(d & ((B[k] >> j & 1) | ((C[k] >> j & 1) << 1))) << k
                    for k in range(n) if k != j)
            assert v ^ (1 << i) ^ (diag << j) == err
            errors.append(err)
        assert rank(errors) <= 1
        strict += recognize(B,C) is None
    return strict


def degree_two_signature(z, width):
    result = 1 | (z << 1)
    offset = width + 1
    for i in range(width - 1):
        if z >> i & 1:
            result |= (z >> (i + 1)) << offset
        offset += width - i - 1
    return result


def degree_two_checks():
    # Fourteen sites allow seven saturated cycles. The degree-two list
    # provably suffices while omitting all selectors of weight 13 or 14.
    n = 14
    succ = [i ^ 1 for i in range(n)]
    groups = cycles(succ)
    rng = Random(73)
    summary = []
    for C in ([0] * n, [rng.randrange(1 << n) for _ in range(n)]):
        # Make the all-ones selector consistent to ensure excluded solutions exist.
        a = sum(parity(row) << i for i, row in enumerate(C))
        retained = []
        omitted = []
        for y in range(1 << n):
            seats = [sum(y >> i & 1 for i in g) for g in groups]
            sat = [group[0] for group, size in zip(groups, seats) if size == 2]
            possible = complete(succ, groups, C, a, y, 0)
            if possible is None:
                continue
            allow = len(sat) <= 6 and sum(sorted(seats)[:-2]) <= 8
            bucket = retained if allow else omitted
            for flips in range(1 << len(sat)):
                x = possible
                for i, j in enumerate(sat):
                    if flips >> i & 1:
                        x ^= 3 << j
                bucket.append(degree_two_signature(x | (y << n), 2*n))
        assert rank(retained + omitted) == rank(retained)
        assert omitted
        summary.append((len(retained), len(omitted), rank(retained)))
    return summary


def run():
    rng = Random(537)
    checked = rejects = 0
    for successor in ([1,0], [1,2,0], [1,0,3,2], [1,0,3,4,2], [1,0,3,2,5,4]):
        n = len(successor)
        for C in product(range(4), repeat=2) if n == 2 else [
                [rng.randrange(1 << n) for _ in range(n)] for _ in range(7)]:
            fibers = exhaustive_fibers(successor, C)
            for a, fiber in enumerate(fibers):
                probes = list(product(range(1 << n), repeat=2)) if n <= 3 else [
                    (rng.randrange(1 << n), rng.randrange(1 << n)) for _ in range(4)]
                for p, q in probes:
                    valid = {parity((p & x) ^ (q & y)) for x, y in fiber}
                    for b in range(2):
                        witness = solve(successor, C, a, p, q, b)
                        assert (witness is not None) == (b in valid)
                        if witness is not None:
                            assert witness in fiber
                        checked += 1
                        rejects += b not in valid
    return checked, rejects


if __name__ == '__main__':
    print('Exact comparisons and rejections:', run())
    print('Exact whole-fiber affine basis comparisons:', span_checks())
    print('Recognition cases and recovered charts:', recognition_checks())
    print('Degree-two retained, omitted, rank:', degree_two_checks())
    print('Strict examples among 32 rank-one perturbations:', distance_checks())
