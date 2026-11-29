"""Exhaust component erasures on complete indexed pairs taken from actual folded sign lists."""

from collections import Counter,defaultdict
from itertools import permutations,product

from check_pivots_from_received_row_parities import faces,labelled,signed_rhs
from interpolating_a_basis_of_the_original_pivot_parities import insert
from shared_quantum_phases import homogeneous_kernel


def prototypes():
    laws = faces()
    groups = []
    for tag in range(4):
        sign = tag//2
        table = laws[1+tag,0,1+sign]
        a,b = next(iter(table))
        c = next(x for x in range(256) if (b,x) in table and (x,a) in table)
        groups.append([(sign,512*tag+u,512*tag+v,table[u,v][0])
                       for u,v in ((a,b),(b,c),(c,a))])
    return groups


def complete(size):
    groups = prototypes()
    plus,minus = groups[0]+groups[1],groups[2]+groups[3]
    stars = [(a+(i,j),b+(k,l)) for a,b in product(plus,minus)
             for i,j,k,l in permutations(range(size),4)]
    rows,pivots = labelled(stars)
    names = sorted({abs(x) for _,a,b in rows for x in (a,b)})
    bit = {v:1<<i for i,v in enumerate(names)}
    tags = defaultdict(set)
    index_marks = set()
    masks = []
    tags_at = []
    rhs = []
    for i,star in enumerate(stars):
        mask = 0
        tag_mask = 0
        for j,(_,a,b,_,k,l) in enumerate(star):
            _,x,y = rows[2*i+j]
            u,v = abs(x),abs(y)
            assert a//512==b//512
            tag_mask |= 1<<(a//512)
            tags[a//512].update((u,v))
            if k<2:
                index_marks.add(u)
            if l<2:
                index_marks.add(v)
            mask ^= bit[u]^bit[v]
        masks.append(mask)
        tags_at.append(tag_mask)
        rhs.append(signed_rhs(rows[2*i])^signed_rhs(rows[2*i+1]))
    component_words = [sum(bit[v] for v in group) for group in tags.values()]
    basis = homogeneous_kernel(len(names),masks)
    assert all((w&m).bit_count()%2==0 for w in component_words for m in masks)
    if size==4:
        index_word = sum(bit[v] for v in index_marks)
        assert all((index_word&m).bit_count()==2 for m in masks)
        assert any(0<(index_word&w).bit_count()<w.bit_count() for w in component_words)
        assert len(basis)>len(component_words)
        return len(rows),len(basis)
    assert len(basis)==len(component_words)==4
    surviving = Counter()
    consistent_row_erasures = []
    for erase in range(16):
        eq = {}
        keep = [i for i,tag in enumerate(tags_at) if not tag&erase]
        consistent = all(insert(eq,masks[i],rhs[i]) for i in keep)
        assert consistent==(not keep)
        # With one row in each bank a singly retained row can always use its
        # private pivot. Only completely unmarked stars still couple two rows.
        erased_rows = sum((tag&erase).bit_count() for tag in tags_at)
        if consistent:
            consistent_row_erasures.append(erased_rows)
        surviving[bool(keep)] += 1
    assert min(consistent_row_erasures)==len(rows)//2
    return len(rows),len(basis),dict(surviving),min(consistent_row_erasures)


if __name__=="__main__":
    print("Complete signed miniature with a spare index, kernel and erasure tests",complete(5))
    print("All-index counterexample rows and kernel dimension",complete(4))
