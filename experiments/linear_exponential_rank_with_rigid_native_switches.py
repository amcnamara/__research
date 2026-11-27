"""Feasible subcubes and actual projected widths on a finite rigid native core."""

from itertools import combinations

from compressing_native_right_extension_messages import edge
from order_independent_rank_of_native_switch_messages import number_rank, prefix_profile
from rigid_high_girth_native_switch_pins import cyclic_core


def compatible_masks(n, core):
    """A bit in a mask identifies a compatible complete right word, for one pole."""
    masks = []
    for (u, v), negative in core:
        corr = bytearray(1 << (n-3))
        both = bytearray(1 << (n-3))
        for y in range(1 << n):
            if ((y >> u) ^ (y >> v)) & 1:
                continue
            byte, bit = divmod(y, 8)
            corr[byte] |= 1 << bit
            if all(((y >> x) ^ (y >> z)) & 1 for x, z in negative):
                both[byte] |= 1 << bit
        masks.append((int.from_bytes(corr, 'little'), int.from_bytes(both, 'little')))
    return masks


def main():
    n, core = cyclic_core()
    data = [edge(n+i, n+j) for i, j in combinations(range(8), 2)
            if (i,j) not in {(0,1), (2,3)}]
    assert len(core) == len(data)
    guards = []
    for (positive, neg), row in zip(core, data):
        guards.append(((edge(*positive),), tuple(edge(u,v,1) for u,v in neg) + (row,)))
    masks = compatible_masks(n, core)
    ambient = (1 << (1 << n))-1
    all_data = [row for row, _ in data]
    ranks = []
    cut_count = 0
    min_free = []
    for k in range(1, 4):
        smallest_cube = k
        min_rank = 1 << k
        for p in combinations(range(len(core)), k):
            valid = ambient
            for i in p:
                valid &= masks[i][0]
            assert valid
            future = [row for i, row in enumerate(all_data) if i not in p]
            assert number_rank(future) == number_rank(all_data)
            best_log = largest_cube = 0
            for j in range(1, k+1):
                for free in combinations(p, j):
                    candidates = valid
                    for i in free:
                        candidates &= masks[i][1]
                    if candidates:
                        rows = [all_data[i] for i in free]
                        largest_cube = max(largest_cube, j)
                        inter = number_rank(rows) + number_rank(future) - number_rank(rows+future)
                        best_log = max(best_log, inter)
            actual, _ = prefix_profile(guards, n+8, p)
            assert actual >= 1 << best_log
            min_rank = min(min_rank, actual)
            smallest_cube = min(smallest_cube, largest_cube)
            cut_count += 1
        ranks.append(min_rank)
        min_free.append(smallest_cube)
    assert min(ranks) >= 2
    print(f'{cut_count} exact prefix-rank/subcube checks')
    print(f'Minimum simultaneous free guard counts at depths 1,2,3: {min_free}')
    print(f'Minimum actual projected ranks at those depths: {ranks}')


if __name__ == '__main__':
    main()
