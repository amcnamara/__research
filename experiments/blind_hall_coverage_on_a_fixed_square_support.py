"""Encode proper positive exact-one clauses in raw cross permissions on a length-only host."""

from collections import defaultdict
from itertools import pairwise


def square_blocks(clause_count):
    blocks = []
    for i in range(2 * clause_count):
        left = (4*i, 4*i+1)
        right = (4*i+2, 4*i+3)
        blocks.extend(((left, right), (right, left)))
    return tuple(blocks)


def edge(n, i, j):
    return 1 << (n*i+j)


def encode(clauses):
    """Return the side and the missing mask; the actual input bits are its n²-bit complement."""
    if not clauses or any(len(c) != 3 or len(set(c)) != 3 for c in clauses):
        raise ValueError("expected a nonempty list of triples of three distinct variable names")
    n = 8 * len(clauses) + 1
    terminal = n-1
    missing = sum(edge(n,i,i) for i in range(terminal))
    occurrences = defaultdict(list)
    for index, clause in enumerate(clauses):
        start = 8 * index
        for variable, slot in zip(clause, (start, start+1, start+5), strict=True):
            occurrences[variable].append(slot)
        # x+y = t+0 and t'+z = 1+0. The two t occurrences agree.
        missing |= edge(n,start+2,start+4) | edge(n,start+4,start+2)
        missing |= edge(n,terminal,start+6)
        missing |= edge(n,start+3,terminal) | edge(n,start+7,terminal)
    for slots in occurrences.values():
        for i,j in pairwise(slots + slots[:1]):
            missing |= edge(n,i,j)
    return n,missing


def named_word(n, true_slots):
    """Choose both terminal vertices, then the row for a true slot or the column for false."""
    rows = sum(1 << i for i in set(true_slots))
    terminal = 1 << (n-1)
    if rows & ~(terminal-1):
        raise ValueError("expected ordinary slot indices")
    columns = ((1 << n)-1) ^ rows
    return rows | terminal | (columns << n)


def easy_word(clause_count):
    return named_word(8*clause_count+1, (8*i+6 for i in range(clause_count)))


def permutations_for_blocks(clause_count):
    n = 8*clause_count+1
    return tuple(tuple(edge(n,a,j) | edge(n,b,k) for j,k in ((c,d),(d,c)))
                 for (a,b),(c,d) in square_blocks(clause_count))


def extend_cover(clauses, assignment):
    """Build a particular informative candidate and its named saturated word from an old cover."""
    n = 8*len(clauses)+1
    truths = set()
    for index, clause in enumerate(clauses):
        x,y,z = (assignment[v] for v in clause)
        if any(b not in (0,1) for b in (x,y,z)) or x+y+z != 1:
            raise ValueError("the supplied word must satisfy each original exact-one clause")
        values = (x,y,x+y,0,x+y,z,1,0)
        truths.update(8*index+i for i,b in enumerate(values) if b)
    guess = 0
    for (rows,cols), options in zip(square_blocks(len(clauses)),
                                    permutations_for_blocks(len(clauses)), strict=True):
        opposite = (rows[0] in truths) != (cols[0] in truths)
        guess |= options[int(opposite)]
    return guess, named_word(n, truths)


def decode_cover(clauses, named):
    """Decode the original assignment and verify it against the received old triples."""
    assignment = {}
    for index, clause in enumerate(clauses):
        for v, port in zip(clause, (0,1,5), strict=True):
            bit = named >> (8*index+port) & 1
            if assignment.setdefault(v,bit) != bit:
                raise ValueError("unequal copies of an original variable")
        if sum(assignment[v] for v in clause) != 1:
            raise ValueError("the decoded old word fails an exact-one clause")
    return assignment


def recover_scopes(n, missing):
    """Recover the old occurrence partition from raw cells, also after any supported saturation."""
    if n <= 1 or (n-1) % 8:
        raise ValueError("expected eight ordinary slots per old clause and one terminal pair")
    starts = range(0,n-1,8)
    sites = {b+p for b in starts for p in (0,1,5)}
    support = sum(edge(n,i,j) for rows,cols in square_blocks((n-1)//8) for i in rows for j in cols)
    raw = missing & ~support
    representatives = {}
    for root in sorted(sites):
        if root in representatives:
            continue
        pending = [root]
        while pending:
            i = pending.pop()
            if i in representatives:
                continue
            representatives[i] = root
            pending.extend(j for j in sites if j not in representatives and raw & edge(n,i,j))
    return tuple(tuple(representatives[b+p] for p in (0,1,5)) for b in starts)
