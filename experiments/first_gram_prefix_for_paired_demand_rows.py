"""Full-support comparison for the paired-list family.

Read the earlier settle log. Only an independently verified failed
direction may remove a hypothesis. Partial tests have smaller coverage.
"""
from global_moment_test_for_a_prescribed_cubic_syndrome import pin_tests
from modular_transport_from_three_diagonal_bits import EmptyTable
from orient_disconnected_fields_by_the_first_surviving_gram_total import column_signs
from shared_integer_from_numbered_cubic_tables import moments, settle
from shuffled_diagonal_supports_of_shared_demands import candidates
from signed_directions_in_several_numbered_field_rows import verify


def index(m,j):
    return m-2*j if 2*j<=m else 2*j-m-1


def search(projected, ids, test, info):
    groups = column_signs(projected[3],ids)
    if groups is None:
        return True
    m, coords = groups
    sizes = [0]*m
    for j,_ in coords:
        sizes[j] += 1
    if m<3 or sorted(sizes)!=[30]*(m-1)+[43]:
        return True
    root = sizes.index(43)
    decrypt = {index(m,j):j for j in range(m)}
    info.update(trials=0,first=[])
    class Excluded(Exception):
        pass

    def ask(mask):
        signs = tuple(1-2*(b ^ int(j in mask)) for j,b in coords)
        rows = verify(projected,ids,signs)
        if rows is None:
            return None
        log = {}
        info['trials'] += 1
        if not test(rows,log):
            info['excluded'] = signs
            raise Excluded
        values = log['values']
        if values != list(range(14,30*m+14,15)):
            return None
        attempted = [w for w in log if type(w) is int]
        if not attempted or attempted != values[:len(attempted)]:
            return None
        first = len(attempted)-1
        info['first'].append(first)
        return decrypt.get(first)

    try:
        total = ask(())
        if total is None:
            return True
        change = []
        for j in range(m):
            if j != root:
                cur = ask((j,))
                if cur is None or abs(total-cur)!=1:
                    return True
                if cur < total:
                    change.append(j)
        if len(change)==total:
            ask(change)
        return True
    except Excluded:
        return False


def trial(tables,length,stats):
    if tables is None:
        return False
    fields = None
    try:
        for ids in candidates(tables):
            if fields is None:
                fields = {q:moments(tables,q) for q in (3,5)}
            projected = {q:p.on(ids) for q,p in fields.items()}
            def test(rows,log):
                return settle(tables,length,ids,rows,log)
            info = stats[ids] = {}
            if not search(projected,ids,test,info):
                return False
    except EmptyTable:
        return False
    return True


def read(matrix, syndrome, marker, budget, stats):
    from read_one_integer_from_numbered_syndrome_rows import layouts
    for layout, (tensor, label) in layouts(matrix, syndrome, marker, budget):
        log = stats[layout] = {0: {}, 1: {}}
        length = max(map(max,tensor))+1
        live = [b for b in (0,1) if trial(pin_tests(tensor,label,b),length,log[b])]
        if len(live)==1:
            return live[0]
    return None
