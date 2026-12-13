"""Intersect the 13ec labelled-edge comparator with complete rotation supports."""
from exchanged_prism_colors_across_a_growing_torus import network
from shared_color_completions_at_the_prism_marker import SharedColorTable


def all_masks(join,root,expected):
    # Test full cells, split cells, mixed internal/external rotations and a row cut.
    chosen = [set(join.unrank(root,bit,j)) for bit,n in enumerate(expected) for j in range(n)]
    outcomes = []
    for left in (set(range(9*8)),
                 {i for i in range(9*16) if i%9<5},
                 {i for i in range(9*16) if i%9 in (0,4,8)},
                 {i for i in range(9*16) if i%36>=18}):
        cover = [set(),set()]
        for selection in chosen:
            bits = int(1 in selection)
            used = 0
            for i in selection&left:
                assert not used&join.contacts[i]
                used |= join.contacts[i]
            mask = 0
            for i in selection-left:
                mask |= join.contacts[i]
            assert used|mask==(1<<len(join.incidence))-1 and not used&mask
            cover[bits].add(used)
        # For distinct left masks x,y, crossing with y's complement fails at
        # every position of x XOR y, irrespective of partial multiplicities.
        assert all(len(cover[b])>1 or n==0 for b,n in enumerate(expected))
        outcomes.append(tuple(map(len,cover)))
    return outcomes


def verify():
    for rows,pair in zip(network(2,1)[:2],((384,144),(192,0)),strict=True):
        join = SharedColorTable(rows,1)
        parts = [join.table(range(i,i+9)) for i in range(0,len(rows),9)]
        root = parts.pop(0)
        peak = 0
        for part in parts:
            root = join.merge(root,part)
            peak = max(peak,len(root.counts))
        assert root.total()==pair
        cuts = all_masks(join,root,pair)
        print("cell join, crossing names, largest surviving table, four pairs of identity ranks",
              root.total(),join.peak,peak,cuts)


if __name__=="__main__":
    verify()
