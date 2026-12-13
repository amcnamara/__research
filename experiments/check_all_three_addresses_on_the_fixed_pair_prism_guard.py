"""Use the preexisting exact three-address sampler on the same labelled inputs.

Regroup by the recovered cells, without using the locations of rows, sources
or zero gadgets. A cheap merge order is sufficient for these finite examples.
"""
from collections import defaultdict
from heapq import heappush,heappop
from random import Random

from fixed_pairs_and_cycle_routed_singletons_in_the_measured_prism import compact,guard
from rotation_covers_for_exchanged_latin_prism_colors import recover
from shared_color_completions_at_the_prism_marker import SharedColorTable


def solve(triples,mark,seed):
    indices = list(range(len(triples)))
    rng = Random(seed)
    rng.shuffle(indices)
    received = [tuple((k,5*x+15) for k,x in enumerate(triples[i])) for i in indices]
    cells,wires = recover(received)
    table = SharedColorTable(received,indices.index(mark))
    parts = {}
    for v,rows in enumerate(cells):
        local = sorted(j for row in rows for j in row.labels)
        part = table.leaf(local[0])
        for j in local[1:]:
            part = table.merge(part,table.leaf(j))
        assert len(part.counts)==3
        parts[v] = part
    links = defaultdict(set)
    for u,v in wires.values():
        links[u].add(v)
        links[v].add(u)
    index = len(cells)
    queue = []
    def offer(i,j):
        possible = len(parts[i].counts)*len(parts[j].counts)
        boundary = (parts[i].boundary^parts[j].boundary).bit_count()
        heappush(queue,(boundary,possible,min(i,j),max(i,j)))
    for i,j in wires.values():
        offer(i,j)
    high = attempts = 0
    while len(parts)>1:
        boundary,size,i,j = heappop(queue)
        if i not in parts or j not in parts:
            continue
        if size>12000000:
            raise ValueError(("candidate product cap",size,table.peak,len(parts)))
        attempts += size
        high = max(high,size)
        parts[index] = table.merge(parts.pop(i),parts.pop(j))
        assert parts[index].boundary.bit_count()==boundary
        links[index] = (links.pop(i)|links.pop(j))-{i,j}
        for k in links[index]:
            links[k].difference_update({i,j})
            links[k].add(index)
            offer(k,index)
        index += 1
    root, = parts.values()
    answer = []
    for b,n in enumerate(root.total()):
        if n:
            for i in [0,n-1,rng.randrange(n)]:
                selected = {indices[j] for j in table.unrank(root,b,i)}
                assert (mark in selected)==b and 3*len(selected)==len(triples)
                assert all(len({triples[e][k] for e in selected})==len(selected)
                           for k in range(3))
                answer.append(selected)
    print("cells",len(cells),"peak rows",table.peak,
          "largest product",high,"intercell pairs tested",attempts)
    return root.total(),answer


def check(h,slot,other):
    for negative in range(2):
        mark = slot*9+1-negative
        result,examples = solve(h.triples,mark,535+negative)
        expected = (h.radix,h.radix*other)
        assert result==(expected[::-1] if negative else expected)
        for selection in examples:
            answer = h.decode(selection)
            assert all(sum(x in answer for x in row)==1 for row in h.rows)
            assert (((mark in selection)^negative)==((h.rows[0][slot] in answer)^(slot==0)))
        print("counts with factor removed",tuple(k//h.radix for k in result))


if __name__=="__main__":
    check(compact(True),0,2)
    check(compact(False),0,0)
    check(guard(1,((1,-1),),1)[1],1,4)
    check(guard(1,((1,),(-1,)),1)[1],1,0)
