"""Find one exterior deletion in the received signed pair graph and return both native words."""

from collections import defaultdict, deque
from dataclasses import dataclass

from choosing_pivot_polarities_before_exterior_pairs import forest_word, parity_error
from numbering_and_sibling_pairs_on_both_native_sat_printers import record_from_native
from replaying_cut_orientations_on_the_numbered_folded_quotient import lift_literal_word


@dataclass
class SiteDeletion:
    cycle: tuple
    tested: tuple
    site: int | None
    exterior: dict | None


def balancing_site(pairs):
    """Return the first verified site on an inconsistent cycle, or certify this search exhausted."""
    edges = set()
    for a,b in pairs:
        u,v = sorted((abs(a),abs(b)))
        if not u or u==v:
            raise ValueError("expected two distinct nonzero signed sites")
        edges.add((u,-v if (a<0) ^ (b<0) else v))
    edges = tuple(sorted(edges))
    full = forest_word(edges)
    satisfied = defaultdict(list)
    conflict = None
    for a,b in edges:
        v = abs(b)
        if (full[a] ^ full[v]) == (b>0):
            satisfied[a].append(v)
            satisfied[v].append(a)
        elif conflict is None:
            conflict = a,v
    if conflict is None:
        return SiteDeletion((),(),None,full)

    # The satisfied graph contains the propagation forest, so it connects the
    # endpoints of the conflicting edge. Its path closes a signed contradiction.
    start, end = conflict
    parent = {start:None}
    queue = deque([start])
    while end not in parent:
        u = queue.popleft()
        for v in satisfied[u]:
            if v not in parent:
                parent[v] = u
                queue.append(v)
    path = []
    v = end
    while v is not None:
        path.append(v)
        v = parent[v]
    cycle = tuple(reversed(path))
    tested = []
    for site in sorted(cycle):
        tested.append(site)
        remaining = [(a,b) for a,b in edges if site != a and site != abs(b)]
        word = forest_word(remaining)
        if parity_error(remaining,word) == 0:
            return SiteDeletion(cycle,tuple(tested),site,dict.fromkeys(full,0) | word)
    return SiteDeletion(cycle,tuple(tested),None,None)


@dataclass
class NativeSitePair:
    deletion: SiteDeletion
    pivots: dict
    words: tuple


def shared_pivots_after_deletion(rows, found):
    """Choose a bank with no failed opposition equation at every pivot."""
    bad_banks = {}
    for p,a,b in rows:
        pivot = abs(p)
        bad = bad_banks.setdefault(pivot, 0)
        if (found.exterior[abs(a)] ^ found.exterior[abs(b)]) != (1 ^ (a<0) ^ (b<0)):
            if found.site not in (abs(a),abs(b)):
                raise ArithmeticError("an edge outside the deletion failed")
            bad_banks[pivot] = bad | (1 << (p<0))
    if 3 in bad_banks.values():
        raise ArithmeticError("a deleted site appeared in both banks of one pivot")
    return {pivot: int(bool(bad & 1)) for pivot,bad in bad_banks.items()}


def received_site_pair(printed):
    """Use only the numbered literal clauses, including every pivot and private address."""
    printed = tuple(printed)
    source, decorated = record_from_native(printed)
    found = balancing_site((a,b) for _,a,b in source.rows)
    if found.exterior is None:
        return NativeSitePair(found,{},())
    bits = found.exterior
    pivots = shared_pivots_after_deletion(source.rows, found)
    identity = {abs(v):abs(v) for row in printed for v in row}
    words = []
    for flip in (0,1):
        raw = {v:bit^flip for v,bit in bits.items()} | pivots
        word,_ = lift_literal_word(printed, source.rows, decorated, identity, raw, 0)
        words.append(word)
    return NativeSitePair(found,pivots,tuple(words))
