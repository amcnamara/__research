"""Direct perfect-matching counts, pinned truth tables and the ternary-to-physical transfer."""

from functools import lru_cache
from itertools import accumulate, product
from random import Random

from matching_parity_prefixes_for_overlapping_hall_source_layers import (
    TypedLayerSelector, determinant, local_gadget, parity_parts,
)


def literal_matchings(rows, removed):
    @lru_cache(maxsize=None)
    def count(alive):
        if not alive:
            return 1
        x = alive & -alive
        others = rows[x.bit_length()-1] & (alive ^ x)
        answer = 0
        while others:
            y = others & -others
            others ^= y
            answer += count(alive ^ x ^ y)
        return answer
    return count(((1 << len(rows))-1) ^ removed)


def pinned_masks(width):
    for marks in product((-1, 0, 1), repeat=width):
        fixed = sum(1 << j for j, x in enumerate(marks) if x >= 0)
        values = sum(1 << j for j, x in enumerate(marks) if x == 1)
        yield fixed, values


def local_tables():
    signatures = exact = partial = joins = mixed = 0
    for arity in range(4):
        sites = tuple(range(arity))
        supports = []
        for table in range(1 << (1 << arity)):
            parts = parity_parts(arity, table)
            if len(parts) <= 1:
                supports.append(table)
                graph, ports = local_gadget(arity, table)
                acquired = []
                for x in range(1 << arity):
                    deleted = sum(1 << s for i, s in enumerate(ports) if x >> i & 1)
                    z = literal_matchings(graph, deleted) & 1
                    assert z == determinant(graph, deleted) == ((table >> x) & 1)
                    acquired.append(z)
                    exact += 1
                for fixed, values in pinned_masks(arity):
                    indices = [x for x in range(1 << arity) if x & fixed == values]
                    assert (sum(acquired[x] for x in indices) & 1) == (sum(table >> x & 1 for x in indices) & 1)
                    partial += 1
                signatures += 1
            # Local arbitrary signatures, including both parities, glued to an unrestricted relation.
            free = (1 << (1 << arity))-1
            src = TypedLayerSelector(arity, [(sites, table)], [(sites, free)], mixed_cap=2)
            for f, v in pinned_masks(arity):
                assert src.cylinder(f, v) == (sum(table >> x & 1 for x in range(1 << arity) if x & f == v) & 1)
                mixed += 1
        for a, b in product(supports, repeat=2):
            src = TypedLayerSelector(arity, [(sites, a)], [(sites[::-1], b)])
            truth = [((a >> x) & 1) & ((b >> sum(((x >> i) & 1) << (arity-1-i)
                                                  for i in sites)) & 1) for x in range(1 << arity)]
            prefix = list(accumulate(truth, lambda u, v: u ^ v, initial=0))
            assert [src.prefix(k) for k in range(len(prefix))] == prefix
            for f, v in pinned_masks(arity):
                assert src.cylinder(f, v) == sum(t for x, t in enumerate(truth) if x & f == v) % 2
                joins += 1
    print("Parity-supported signatures, full and partial local boundaries, joint pinned comparisons",
          "and mixed-table pinned comparisons", signatures, exact, partial, joins, mixed, flush=True)


def random_layers():
    rng = Random(39051)
    cases = restricted = refused = 0
    for width in range(1, 9):
        for _ in range(24):
            layers = []
            for side in (0, 1):
                sites = list(range(width))
                rng.shuffle(sites)
                layer = []
                while sites:
                    arity = min(len(sites), rng.randint(1, 3))
                    terms = tuple(sites[:arity])
                    del sites[:arity]
                    table = rng.randrange(1, 1 << (1 << arity))
                    layer.append((terms, table))
                layers.append(layer)
            src = TypedLayerSelector(width, *layers, mixed_cap=2*width)
            truth = [src.value(x) for x in range(1 << width)]
            for _ in range(16):
                fixed = rng.getrandbits(width)
                val = rng.getrandbits(width) & fixed
                total = sum(bit for i, bit in enumerate(truth) if i & fixed == val)
                assert total % 2 == src.cylinder(fixed, val)
                stop = rng.randrange(len(truth)+1)
                assert src.prefix(stop) == sum(truth[:stop]) % 2
                restricted += 1
            if src.mixed:
                try:
                    TypedLayerSelector(width, *layers, mixed_cap=src.mixed-1)
                except ValueError:
                    refused += 1
                else:
                    raise AssertionError("Unsupported mixed layers passed the cap")
            cases += 1
    for left, right in (([((0, 0), 2)], [((0, 1), 2)]), ([((0,), 2)], [((0, 1), 2)]),
                        ([((0, 2), 2)], [((0, 1), 2)]), ([((0, 1), 16)], [((0, 1), 2)])):
        try:
            TypedLayerSelector(2, left, right)
        except ValueError:
            pass
        else:
            raise AssertionError("Malformed ports or truth table were accepted")
    print("Independent randomly ordered two-layer instances, pinned/prefix pairs, cap refusals",
          cases, restricted, refused, flush=True)


if __name__ == "__main__":
    local_tables()
    random_layers()
