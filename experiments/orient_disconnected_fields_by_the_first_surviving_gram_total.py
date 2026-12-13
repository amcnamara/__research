"""Use the existing ascending Gram loop to propose a signed direction.

No deduction on an arbitrary input comes from an inferred graph alone.
Only a failed full test may rule out the marker. A callback is used only
for the finite spectrum comparison in the checker.
"""
from itertools import combinations
from global_moment_test_for_a_prescribed_cubic_syndrome import pin_tests
from modular_transport_from_three_diagonal_bits import EmptyTable
from shared_integer_from_numbered_cubic_tables import moments, settle
from shuffled_diagonal_supports_of_shared_demands import candidates
from signed_directions_in_several_numbered_field_rows import verify


def column_signs(rows, ids):
    """Partition the nonzero columns up to sign, retaining their phases."""
    blocks = {}
    sites = []
    for i in ids:
        col = tuple(row.get((i,), 0) % 3 for row in rows)
        if not any(col):
            return None
        rev = tuple(-a % 3 for a in col)
        key = min(col, rev)
        j, phase = blocks.setdefault(key, (len(blocks), int(col != key)))
        sites.append((j, phase ^ int(col != key)))
    return len(blocks), sites


def prefix(log, m):
    """Extract a proposal statistic from a *passing* original settle log."""
    if log.get("values") != list(range(14, 30*m+14, 15)):
        return None
    attempted = [a for a in log if type(a) is int]
    if not attempted or attempted != log['values'][:len(attempted)]:
        return None
    if 'failure' in log[attempted[-1]]:
        return None
    return m-(len(attempted)-1)


def search(projected, ids, test, info):
    grouped = column_signs(projected[3], ids)
    if grouped is None:
        return True
    m, sites = grouped
    if m < 3 or len(ids) != 30*m+13:
        return True
    info.update(groups=m, trials=0)
    class Excluded(Exception):
        pass

    def ask(flips):
        signs = tuple(1-2*(b ^ int(j in flips)) for j, b in sites)
        rows = verify(projected, ids, signs)
        if rows is None:
            return None
        log = {}
        info['trials'] += 1
        if not test(rows, log):
            info['excluded'] = signs
            raise Excluded
        return prefix(log, m)

    try:
        base = ask(())
        if base is None:
            return True
        single = [ask((i,)) for i in range(m)]
        if None in single:
            return True
        graph = [[] for _ in range(m)]
        for i, j in combinations(range(m), 2):
            pair = ask((i, j))
            if pair is None:
                return True
            delta = base-single[i]-single[j]+pair
            if not delta:
                continue
            if abs(delta) != 2:
                return True
            graph[i].append((j, delta > 0))
            graph[j].append((i, delta > 0))
        known = {0: False}
        order = [0]
        for i in order:
            for j, d in graph[i]:
                b = known[i] ^ d
                if j in known and known[j] != b:
                    return True
                if j not in known:
                    order.append(j)
                    known[j] = b
        if len(known) == m:
            info['edges'] = sum(map(len, graph))//2
            ask({i for i, b in known.items() if b})
        return True
    except Excluded:
        return False


def trial(tables, length, stats):
    if tables is None:
        return False
    fields = None
    try:
        for ids in candidates(tables):
            if fields is None:
                fields = {q: moments(tables, q) for q in (3, 5)}
            projected = {q: p.on(ids) for q, p in fields.items()}

            def test(rows, log):
                return settle(tables, length, ids, rows, log)
            info = stats[ids] = {}
            if not search(projected, ids, test, info):
                return False
    except EmptyTable:
        return False
    return True


def read(matrix, syndrome, marker, budget, stats):
    from read_one_integer_from_numbered_syndrome_rows import layouts
    for layout, (tensor, label) in layouts(matrix, syndrome, marker, budget):
        log = stats[layout] = {0: {}, 1: {}}
        length = max(map(max, tensor))+1
        live = [b for b in (0, 1) if trial(pin_tests(tensor, label, b), length, log[b])]
        if len(live) == 1:
            return live[0]
    return None
