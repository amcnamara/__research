"""Use token-overlap orientation before testing both field row spaces."""
from global_moment_test_for_a_prescribed_cubic_syndrome import pin_tests
from modular_transport_from_three_diagonal_bits import EmptyTable
from shared_integer_from_numbered_cubic_tables import moments, totals
from shuffled_diagonal_supports_of_shared_demands import candidates
from signed_directions_in_several_numbered_field_rows import verify
from signs_and_capacities_from_overlapping_token_lists import recover


def join(proof, projected):
    """Use one calculated support and both exact field offsets."""
    if proof is None or set(projected) != {3, 5}:
        return None
    ids = tuple(i for i, b in proof.support)
    signs = tuple(2*b-1 for i, b in proof.support)
    named = verify(projected, ids, signs)
    if named is None:
        return None
    values = totals(len(ids), named)
    lo, hi = proof.bounds
    return named, values, [w for w in values if lo <= w <= hi]


def trial(tables, length, stats):
    if tables is None:
        stats['reason'] = 'binary'
        return False
    fields = None
    try:
        for ids in candidates(tables):
            info = stats[ids] = {}
            proof = recover(tables, ids, length, info)
            if proof is None:
                continue
            if fields is None:
                fields = {q: moments(tables, q) for q in (3, 5)}
            projected = {q: p.on(ids) for q, p in fields.items()}
            answer = join(proof, projected)
            if answer is None:
                continue
            info.update(orientation=proof.support, bounds=proof.bounds, results=answer)
            if not answer[2]:
                stats['reason'] = 'no common total'
                return False
    except EmptyTable:
        stats['reason'] = 'inconsistent field'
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
