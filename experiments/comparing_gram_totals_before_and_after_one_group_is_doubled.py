"""Three versions of one query per ordinary group, each followed by an ordinary check.

Mode "double" probes a verified residue on one weighted sum per group.
Mode "outside" uses unweighted non-CRT totals. Mode "transfer" takes
unweighted CRT totals from either mark to propose signs for both marks.
Only an independently checked exclusion may discard a live mark.
"""
from global_moment_test_for_a_prescribed_cubic_syndrome import gram_screen, pin_tests
from modular_transport_from_three_diagonal_bits import EmptyTable
from orient_disconnected_fields_by_the_first_surviving_gram_total import column_signs
from shared_integer_from_numbered_cubic_tables import Space, moments, settle
from shuffled_diagonal_supports_of_shared_demands import candidates
from signed_directions_in_several_numbered_field_rows import verify


def propose(projected, ids, probe, mode):
    if mode not in ("double", "outside", "transfer"):
        raise ValueError("unknown probe mode")
    grouped = column_signs(projected[3], ids)
    if grouped is None:
        return None
    m, names = grouped
    blocks = [[] for _ in range(m)]
    for i, (j, b) in zip(ids, names, strict=True):
        blocks[j].append((i, 1-b))
    if m < 3 or sorted(map(len,blocks)) != [30]*(m-1)+[43]:
        return None
    root = next(j for j, row in enumerate(blocks) if len(row) == 43)
    reverse = set()
    target = 28
    if mode != 'outside':
        # The two CRT modes verify one projection per group and prime.
        full = {q: Space(q) for q in projected}
        for q, space in full.items():
            for eq in projected[q]:
                space.add(eq)
        for j, row in enumerate(blocks):
            labels, bits = zip(*row)
            signed = tuple(2*b-1 for b in bits)
            sub = {q: p.on(labels) for q, p in full.items()}
            rows = verify(sub, labels, signed)
            if rows is None:
                return None
            residue = next(r for r in range(15) if all(r % q == v[1] for q,v in rows.items()))
            if j == root:
                target = ({14:29} if mode == "double" else {0:15, 13:58}).get(residue)
                if target is None:
                    return None
            elif residue:
                return None
    for j, other in enumerate(blocks):
        if j == root:
            continue
        terms = tuple(blocks[root]+other*(1+int(mode == "double")))
        if probe(terms, target):
            reverse.add(j)
    return tuple(1-2*(b ^ int(j in reverse)) for j,b in names)


def obtain(tables, length, log, mode):
    if tables is None:
        return None, []
    try:
        fields = None
        proposals = []
        for ids in candidates(tables):
            if fields is None:
                fields = {q:moments(tables,q) for q in (3,5)}
            projected = {q:p.on(ids) for q,p in fields.items()}
            calls = log[ids] = []
            def probe(terms, target):
                stats = {}
                calls.append(stats)
                return gram_screen(tables, length+1, stats,total=(terms,target))
            signs = propose(projected, ids, probe, mode)
            if signs is not None:
                proposals.append((ids, signs))
        return (fields or {}), proposals
    except EmptyTable:
        return None, []


def survives(tables, length, fields, proposals, log):
    if fields is None:
        return False
    if not proposals:
        return True
    try:
        if not fields:
            fields = {q:moments(tables,q) for q in (3,5)}
        for ids, signs in proposals:
            projected = {q:p.on(ids) for q,p in fields.items()}
            rows = verify(projected, ids, signs)
            if rows is None:
                continue
            stats = {}
            log.setdefault("checks",[]).append(stats)
            if not settle(tables, length, ids, rows, stats):
                return False
    except EmptyTable:
        return False
    return True


def read(matrix, syndrome, marker, budget, stats, *, mode="double"):
    from read_one_integer_from_numbered_syndrome_rows import layouts
    for layout, (tensor, label) in layouts(matrix, syndrome, marker, budget):
        log = stats[layout] = {0: {}, 1: {}}
        length = max(map(max,tensor))+1
        tabs = [pin_tests(tensor,label,b) for b in (0,1)]
        data = [obtain(t,length,log[b],mode) for b,t in enumerate(tabs)]
        live = []
        for b,t in enumerate(tabs):
            fields, candidates_b = data[b]
            guesses = candidates_b+data[1-b][1] if mode == "transfer" else candidates_b
            if survives(t,length,fields,guesses,log[b]):
                live.append(b)
        if len(live) == 1:
            return live[0]
    return None
