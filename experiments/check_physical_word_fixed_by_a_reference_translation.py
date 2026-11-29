"""Price complete printed words fixed by the half-row automorphism on the homogeneous input."""

from collections import Counter
from random import Random

from boolean_gates_in_four_lift_matchings import EVEN
from check_sat_loss_at_five_row_junctions import literal_masks, loss, print_native
from companion_width_on_one_four_corner_matrix import CompanionLayout, sheet_map
from counting_rounds_on_doubled_four_corner_prints import layer_edges
from robust_matching_repairs_on_four_row_lifts import twin_pairs


def local_attainers():
    tables = {}
    for decorated in (False, True):
        anchor, last, (rows,) = print_native([(1,2,3)], decorated)
        masks = literal_masks(rows)
        costs = {}
        for root in (0,1):
            for truth in range(8):
                pinned = truth | (root << (anchor-1))
                price, filling = min((loss(masks, pinned | (f << anchor)), f)
                                     for f in range(1 << (last-anchor)))
                assert price == int(truth == 0)
                costs[root,truth] = loss(masks, pinned | (filling << anchor))
        tables[len(rows)] = costs
    return tables


def physical_involution():
    layout = CompanionLayout(1, 1)
    edges = layer_edges(layout.width, layout.degree, Random(1977))
    lift = layout.lift(edges, [0]*layout.rows)
    gate_map, modules, fibers = sheet_map(layout, lift, lift, 1, [0]*layout.width)
    assert all(j!=i and modules[j]==i for i,j in enumerate(modules))
    assert all(fibers[j]==i for i,j in enumerate(fibers))
    g = len(gate_map)
    old = lift.clauses
    n = layout.width
    orbits = {w: (w+1)//2 if w<=4*n else w-2*n for w in lift.variables}
    tests = 1 << (4*n)
    for word in range(tests):
        values = {w: (word >> (j-1))&1 for w,j in orbits.items()}
        assert lift.old_loss(values) == len(old)//8
    invariant = lift.encode({w: 0 for w in lift.variables})
    planted = lift.encode({w: (w-1)%2 for w in lift.variables})
    left, right = (twin_pairs(word,lift.fibers) for word in (invariant,planted))
    assert all(left[f]==left[k] for f,k in enumerate(fibers))
    types = Counter()
    for i, (key, mask) in enumerate(lift.base):
        if i<124*g:
            j = 124*gate_map[i//124]+i%124
        else:
            module, offset = divmod(i-124*g,156)
            j = 124*g+156*(modules[6*g+module]-6*g)+offset
        assert i!=j and lift.base[j] == (tuple(fibers[f] for f in key),mask)
        types[mask, tuple(left[f] for f in key), tuple(right[f] for f in key)] += 1
    totals = {}
    for size, costs in local_attainers().items():
        for root in (0,1):
            energies = [0,0]
            for (mask, a, b), count in types.items():
                for t in EVEN:
                    wrong_corners = [c for c in range(8) if c.bit_count()%2 != ((mask>>t)&1)]
                    for trial,pairs in enumerate((a,b)):
                        bits = sum(((x>>((t>>j)&1))&1)<<j for j,x in enumerate(pairs))
                        energies[trial] += count * sum(costs[root,bits^c] for c in wrong_corners)
            assert energies == [4*g+len(old)//4, 4*g]
            totals[size,root] = tuple(energies)
    # Arbitrary damage in paired fibers still gives equal wire votes on each exchanged pair.
    rng = Random(223)
    storage = bytearray((lift.fibers+3)//4)
    for i,j in enumerate(fibers):
        if i <= j:
            value = rng.randrange(4)
            storage[i//4] |= value << (2*(i%4))
            storage[j//4] |= value << (2*(j%4))
    rounded = lift.round_wires(int.from_bytes(storage, "little"))
    assert all(rounded[w] == rounded[1+((w-1)^1)] for w in range(1,4*n+1))
    assert lift.old_loss(rounded) == len(old)//8
    return len(old), tests, len(lift.base), len(fibers), len(types), totals


if __name__ == "__main__":
    print("Old rows, fixed words, ordered groups tested, fibers, local types, physical minima",
          physical_involution(), flush=True)
