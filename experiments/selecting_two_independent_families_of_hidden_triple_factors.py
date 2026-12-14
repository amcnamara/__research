"""Use two linear matroids to select rows and zero factors together.

No reference graph, eliminated section or vertex labels enter witness().
"""
from collections import deque

from recovering_forced_triples_from_compressed_polar_equations import (
    add,apply,basis,full_planes,solver,thin,transpose,values)


def common(rows,lines):
    """Shortest exchange paths as in normal_channel_search.plane_selection.

    Each column now has an arbitrary binary vector in *both* matroids.
    Give the path lengths to the checker for the comparison with greed.
    """
    I=set()
    ground=set(range(len(rows)))
    lengths=[]
    while True:
        old=sorted(I)
        out=sorted(ground-I)
        L=solver([rows[j] for j in old])[0]
        R=solver([lines[j] for j in old])[0]
        # Exchange cycles are encoded by their coordinates on old.
        left={j:L(rows[j]) for j in out}
        right={j:R(lines[j]) for j in out}
        prev={j:None for j in out if left[j] is None}
        todo=deque(prev)
        while todo:
            j=todo.popleft()
            if j in I:
                mask=1<<old.index(j)
                adj=[h for h in out if left[h] is not None and mask & left[h]]
            elif right[j] is None:
                count=0
                while j is not None:
                    I.symmetric_difference_update([j])
                    count+=1
                    j=prev[j]
                lengths.append(count)
                assert all(len(basis(V[i] for i in I))==len(I) for V in (rows,lines))
                break
            else:
                adj=[h for z,h in enumerate(old) if (right[j]>>z)&1]
            for h in adj:
                if h not in prev:
                    prev[h]=j
                    todo.append(h)
        else:
            return sorted(I),lengths


def witness(n,rows):
    F=thin(n,rows)
    log=[]
    planes=full_planes(n,F,log)
    options=[]
    for h,((a,b),_) in planes.items():
        f=add(F,h)
        W=solver(transpose(n,[a,b]))[0]
        # Unique forbidden local value. Each nonzero local normal has one
        # hyperplane avoiding it, on which the product certainly vanishes.
        bad,=[x for x in range(4) if values([f],W(x))]
        for i,u in enumerate((a,b,a^b),1):
            options.append((h,u,1^((i&bad).bit_count()&1)))
    chosen,steps=common([a for a,b,c in options],[b for a,b,c in options])
    log.append(("augment",steps))
    if len(chosen)!=len(F):
        return None,log
    U=[options[i][1] for i in chosen]
    y=sum(options[i][2]<<j for j,i in enumerate(chosen))
    hit=solver(transpose(n,U))[0](y)
    assert hit is not None and not values(F,hit)
    return hit,log
