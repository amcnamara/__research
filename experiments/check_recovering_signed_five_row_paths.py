"""Reconstruct shuffled and gauged microscopic clauses and score words on their input names."""

from random import Random

import networkx as nx

from affordable_source_cuts_on_walsh_expanders import source_rows
from check_sat_loss_at_five_row_junctions import print_native
from recovering_signed_five_row_paths import recover_printed_junctions
from sampling_the_rank_one_walsh_source import RankOneWalshLaw


def literal_loss(rows, word):
    return sum(not any(word[abs(lit)] ^ (lit<0) for lit in row) for row in rows)


def canonical_rows(clauses, decorated):
    """Stream the ordinary printer without retaining a second copy of the full formula."""
    anchor = max(abs(v) for row in clauses for v in row)+1
    cursor = anchor
    for row in clauses:
        root,end,blocks = print_native([row],decorated)
        def translate(lit):
            v = abs(lit)
            name = (v if v < root else anchor if v == root else cursor+v-root)
            return -name if lit<0 else name
        for r in blocks[0]:
            yield tuple(map(translate,r))
        cursor += end-root


def scramble(clauses, decorated, rng):
    top = max(abs(v) for row in clauses for v in row)+1+(10+3*decorated)*len(clauses)
    modulus = 1 << top.bit_length()
    def renamed(lit):
        v = abs(lit)
        label = 101+((117*v+193) % modulus)
        flip = (v*7297).bit_count() % 2
        return -label if flip ^ (lit<0) else label
    rows = []
    for j,row in enumerate(canonical_rows(clauses,decorated)):
        r = tuple(map(renamed,row))
        if j & 1:
            r = r[::-1]
        offset = j%3
        rows.append(r[offset:]+r[:offset])
    rng.shuffle(rows)
    return rows,renamed


def small_controls():
    rng = Random(571)
    compared = rejected = rows_seen = 0
    for size in (3,5,8,12):
        source = [tuple(rng.sample([v*(-1 if rng.randrange(2) else 1) for v in (1,5,17)],3))
                  for _ in range(size)]
        for decorated in (False,True):
            printed, _ = scramble(source,decorated,rng)
            rows_seen += len(printed)
            recovered,flag,coord = recover_printed_junctions(printed)
            assert flag == decorated and len(recovered) == size
            verified = tuple(canonical_rows(recovered,flag))
            for _ in range(64):
                canonical = {v:rng.randrange(2) for v in coord}
                actual = {abs(w):canonical[v] ^ (w<0) for v,w in coord.items()}
                assert literal_loss(verified,canonical) == literal_loss(printed,actual)
                compared += 1
            repeated = printed[:]
            repeated[0] = repeated[1]
            # Reversing one anchor literal of one closing row preserves all occurrences.
            counts = {}
            for row in printed:
                for v in row:
                    counts[abs(v)] = counts.get(abs(v),0)+1
            anchor = max(counts,key=counts.get)
            changed = printed[:]
            pos = next(i for i,row in enumerate(printed)
                       if any(counts[abs(v)] == 4 for v in row))
            changed[pos] = tuple(-v if abs(v) == anchor else v for v in changed[pos])
            for bad in (changed,repeated):
                try:
                    recover_printed_junctions(bad)
                except ValueError:
                    rejected += 1
                else:
                    raise AssertionError("malformed native rows survived reprinting")
    return rows_seen,compared,rejected


def complete_fixture(decorated):
    graph = nx.complete_graph(8)
    graph.remove_edges_from((i,i+1) for i in range(0,8,2))
    source = source_rows(graph,False)
    rng = Random(607421+decorated)
    printed,renamed = scramble(source,decorated,rng)
    law = RankOneWalshLaw.from_printed(printed)
    named = law.sample_exact(rng)
    oldnames = {abs(v) for row in source for v in row}
    old = {v:named[abs(renamed(v))] ^ (renamed(v)<0) for v in oldnames}
    scores = literal_loss(source,old),literal_loss(printed,named)
    assert scores == (0,0)
    return len(printed),len(named),scores


if __name__ == "__main__":
    print("small native rows, random energy comparisons, refused changes", *small_controls())
    for decoration in (False, True):
        print("complete shuffled native input, NAE", decoration, complete_fixture(decoration))
