"""A supported five-cycle and triangle with no exact completion at the returned deletion."""

from dataclasses import dataclass
from itertools import product

from connected_five_clause_folded_sat_fixture import numbered_rows


@dataclass
class GuardedWings:
    rows: tuple
    old: tuple
    tested_positions: int
    index_count: int
    records: tuple


def guarded_wings(copies=1, *, heavy=4):
    if min(copies, heavy) < 1:
        raise ValueError("expected positive frame multiplicities")
    # Five distinct proper signed clauses on one scope, with mixed old word 001.
    old = tuple(tuple(-(i+1) if corner >> i & 1 else i+1 for i in range(3))
                for corner in (7, 0, 2, 3, 4))
    assert all(any((1 >> (abs(v)-1) & 1) != (v < 0) for v in clause) for clause in old)
    labels = tuple(product(range(8), repeat=4))
    keep = [tuple(i for i, (x, t, u, v) in enumerate(labels)
                  if x != forbidden and t and u and v) for forbidden in (7, 0)]
    domains = tuple(sum(1 << i for i in side) for side in keep)
    assert all(d.bit_count() == 7**4 for d in domains)
    left = tuple(tuple(sum(1 << i for i in keep[b] if not (labels[i][0] >> j & 1))
                       for j in range(3)) for b in (0, 1))
    first_zero = tuple(sum(1 << i for i in keep[0] if (labels[i][0] & ((2 << j)-1)) == (1 << j)-1)
                       for j in range(3))
    first_one = tuple(sum(1 << i for i in keep[1] if (labels[i][0] & ((2 << j)-1)) == 1 << j)
                      for j in range(3))
    assert sum(first_zero) == domains[0] and sum(first_one) == domains[1]
    wings = tuple(sum(1 << i for i in keep[0] if labels[i][0] == 0 and (labels[i][1] & 1) == bit)
                  for bit in range(2))
    delta = wings[0] ^ wings[1]
    holes = (first_zero[0] ^ delta, first_zero[1], first_zero[2])
    assert delta & first_zero[0] == delta
    # Sites 1..5 are two wings at center 5 with a three-edge path between their tips.
    masks = {5: 0, 1: domains[0] ^ wings[0], 4: domains[0] ^ wings[1],
             6: 0, 7: domains[1] ^ first_one[0], 8: domains[1] ^ first_one[1]}
    for j in range(2):
        masks[j+2] = masks[j+1] ^ domains[0] ^ holes[j]
    assert masks[3] ^ masks[4] == domains[0] ^ holes[2]
    guard = ((6, 7), (6, 8), (7, 8))
    assert all(masks[a] ^ masks[b] == domains[1] ^ first_one[j] for j, (a, b) in enumerate(guard))

    # Both charts have the same tagged unsigned scope. A site's actual key is its
    # zero-extended canonical mask and copy index, including across the two charts.
    names = {}
    records = []
    for v, table in masks.items():
        domain = domains[int(v >= 6)]
        names[min(table, domain ^ table), v-1] = v
    prototype = [(j, (5, tip), guard[j], heavy if j == 0 else 1)
                 for tip in (1, 4) for j in range(3)]
    prototype.extend((j, (j+1, j+2), None, 1) for j in range(3))
    inventory = []
    tested = 0
    for j, pos, neg, weight in prototype:
        terms = []
        used = set(pos) | set(neg or ())
        available = iter(i for i in range(60) if i+1 not in used)
        for bank, special in enumerate((pos, neg)):
            domain = domains[bank]
            forced = left[bank][j] if bank else domain ^ left[bank][j]
            optional = domain ^ forced
            top = 1 << (domain.bit_length()-1)
            hole = top if top & optional else optional & -optional
            for slot in range(15):
                if slot == 0 and special is not None:
                    first, second = (masks[v] for v in special)
                    ix, iy = (v-1 for v in special)
                    reverse = False
                else:
                    ix, iy = next(available), next(available)
                    # Fresh masks keep filler endpoints private with the same 60 indices.
                    for point in keep[bank]:
                        first = 1 << point
                        second = first ^ domain ^ hole
                        keys = ((min(first, domain ^ first), ix), (min(second, domain ^ second), iy))
                        if first != top and all(key not in names for key in keys):
                            break
                    else:
                        raise ArithmeticError("ran out of fresh folded filler masks")
                    reverse = slot % 2 == 0
                diff = first ^ second
                assert diff not in (0, domain) and diff & forced == forced
                assert min(first, domain ^ first) != min(second, domain ^ second)
                tested += len(keep[bank])
                for table, index in ((first, ix), (second, iy)):
                    canon = min(table, domain ^ table)
                    key = (canon, index)
                    site = names.setdefault(key, len(names)+1)
                    sign = (table != canon) ^ reverse
                    terms.append(-site if sign else site)
                    records.append((site, index, canon, sign, bank, j))
        assert len(terms) == len(set(map(abs, terms))) == 60
        assert len({record[1] for record in records[-60:]}) == 60
        for _ in range(weight):
            inventory.extend(((tuple(terms), 1), (tuple(-v for v in terms), 1)))
    assert set(names.values()) == set(range(1, len(names)+1))
    return GuardedWings(tuple(numbered_rows(inventory, copies)), old, tested, 60, tuple(records))
