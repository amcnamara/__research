"""Name a Hall clique from positive permissions when the public square support has rank ≥ n−1."""

from itertools import combinations, permutations

from graphic_nullity_gates_for_bipartite_matching_witnesses import GateList, sorted_counts
from naming_hall_cuts_with_one_unmatched_pair import CutProgram, opposite_marks


def block_reference_failures(c, n, blocks):
    """Positive absence rails for exposed sites and edges in supported (n−1)-matchings."""
    blocks = tuple((tuple(rows), tuple(cols)) for rows, cols in blocks)
    covered_rows = [i for rows, _ in blocks for i in rows]
    covered_cols = [j for _, cols in blocks for j in cols]
    if (n < 1 or any(len(rows) != len(cols) or len(rows) not in (1, 2) for rows, cols in blocks)
            or any(k not in range(n) for k in covered_rows+covered_cols)
            or len(set(covered_rows)) != len(covered_rows) or len(set(covered_cols)) != len(covered_cols)
            or len(covered_rows) < n-1):
        raise ValueError("expected disjoint balanced squares or singletons covering at least n−1 per shore")
    isolated_rows = sorted(set(range(n))-set(covered_rows))
    isolated_cols = sorted(set(range(n))-set(covered_cols))
    profiles = []
    for rows, cols in blocks:
        sizes = {}
        for size in (len(rows), len(rows)-1):
            options = []
            for selected in combinations(rows, size):
                for order in permutations(cols, size):
                    cells = tuple(n*i+j for i,j in zip(selected,order,strict=True))
                    # One permitted cell prevents this literal missing-edge option.
                    options.append((cells, c.fold(14, cells, 0)))
            sizes[size] = options
        profiles.append(sizes)

    no_row, no_col = [c.one]*n, [c.one]*n
    no_edge = [c.one]*(n*n)
    # With one isolated pair, every block is full. Otherwise exactly one is short.
    deficit_choices = (None,) if isolated_rows else range(len(blocks))
    for deficit in deficit_choices:
        local = [sizes[len(rows)-int(b == deficit)] for b,((rows,_),sizes)
                 in enumerate(zip(blocks,profiles,strict=True))]
        blocked = [c.fold(8, (bad for _,bad in options), 1) for options in local]
        prefix = [c.zero]
        for bad in blocked:
            prefix.append(c.either(prefix[-1],bad))
        suffix = c.zero
        for b in reversed(range(len(blocks))):
            rows, cols = blocks[b]
            other = c.either(prefix[b],suffix)
            suffix = c.either(suffix,blocked[b])
            options = local[b]
            for i in rows:
                bad = c.fold(8,(bad for cells,bad in options if all(e//n != i for e in cells)),1)
                no_row[i] = c.both(no_row[i], c.either(other,bad))
            for j in cols:
                bad = c.fold(8,(bad for cells,bad in options if all(e%n != j for e in cells)),1)
                no_col[j] = c.both(no_col[j], c.either(other,bad))
            for i in rows:
                for j in cols:
                    e = n*i+j
                    bad = c.fold(8,(bad for cells,bad in options if e in cells),1)
                    no_edge[e] = c.both(no_edge[e], c.either(other,bad))
        for i in isolated_rows:
            no_row[i] = prefix[-1]
        for j in isolated_cols:
            no_col[j] = prefix[-1]
    return no_row, no_col, no_edge


def cut_from_reference_failures(c, n, unseen, no_sink, no_back):
    """Compile the full Hall word given positive absence rails for a nonempty reference family."""
    def outside_columns(rows):
        return [c.fold(8,(c.either(rows[i],n*i+j) for i in range(n)),1) for j in range(n)]

    for _ in range(n-1):
        outside = outside_columns(unseen)
        unseen = [c.both(unseen[i], c.fold(8, (c.either(outside[j],no_back[n*i+j])
                                               for j in range(n)),1)) for i in range(n)]
    outside = outside_columns(unseen)
    decision = c.fold(8,(c.either(unreached,blocked) for unreached,blocked
                        in zip(outside,no_sink,strict=True)),1)
    # A reference has one exposed row. At least one row mark is zero on every promised input.
    reached = opposite_marks(c,unseen,n)
    selected = [c.both(decision,w) for w in reached+outside]
    vertices = []
    for i, yes in enumerate(selected):
        counts, _ = sorted_counts(c,selected[:i]+selected[i+1:])
        vertices.append((yes,counts[n+1]))
    return CutProgram(c,tuple(range(n*n)),decision,tuple(vertices))


def square_cut(n, blocks):
    """All n² raw permissions are inputs, including all entries outside the public blocks."""
    c = GateList(n*n)
    return cut_from_reference_failures(c,n,*block_reference_failures(c,n,blocks))
