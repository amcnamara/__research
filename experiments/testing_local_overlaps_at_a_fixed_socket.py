"""A necessary-condition enumeration of two planted tables meeting at any one site.

The host table is fixed. Its only additional property is that any row which
is exterior to it meets it at at most one site. Do not assume any particular
arrangement of exterior rows.
"""
from itertools import permutations
from freezing_six_prism_zeros_by_one_regular_socket_table import TILE


rows = {(x,c):J for c,L in enumerate(TILE) for J in L for x in J}
incident = [{(rows[x,c],c) for c in range(3) if (x,c) in rows} for x in range(36)]


def footprint(p):
    hits = set()
    def grow(image,used,outside,pending):
        if not pending:
            hits.add(tuple(sorted(image.items())))
            return
        key = next(iter(pending))
        J,c = key
        a = next(i for i in J if i in image)
        b,d = (i for i in J if i!=a)
        R = rows.get((image[a],p[c]))
        rest = pending-{key}
        if R is None:
            if b not in image and d not in image:
                grow(image,used,outside|{b,d},rest)
            return
        if b in outside or d in outside:
            return
        u,v = (i for i in R if i!=image[a])
        for x,y in ((u,v),(v,u)):
            if (image[b]!=x if b in image else x in used):
                continue
            if (image[d]!=y if d in image else y in used):
                continue
            extra = set()
            for w in (b,d):
                if w not in image:
                    extra.update(incident[w]-{key})
            grow({**image,b:x,d:y},used|{x,y},outside,rest|extra)

    for i in range(36):
        for v in range(36):
            grow({i:v},{v},set(),incident[i])
    return hits


if __name__=="__main__":
    for p in permutations(range(3)):
        ans = footprint(p)
        print("one anchored site",p,len(ans),flush=True)
        assert ans==({tuple((i,i) for i in range(36))} if p==(0,1,2) else set())
