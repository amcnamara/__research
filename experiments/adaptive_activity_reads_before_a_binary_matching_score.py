"""Exact activity-read budgets for one remaining characteristic-two matching contraction."""

from fractions import Fraction
from itertools import combinations, product

from characteristic_two_helper_weights_for_native_exact_one import block_table


def separated_prediction(field_size, width, distance, reads):
    """Sharp success for a two-word tensor on independent uniform projective points."""
    if not (field_size >= 2 and 0 <= distance <= width and 0 <= reads <= width):
        raise ValueError("invalid field, width, distance or budget")
    if reads >= distance-2:
        return Fraction(1)
    q = field_size
    return 1-Fraction(q,q+1)**width*Fraction(q-1,q)**reads


def forbidden_triples(field, table):
    """Triples with a nonzero complementary quadratic after generic product projection."""
    if not table or len(table) & (len(table)-1):
        raise ValueError("expected a full Boolean array")
    width = len(table).bit_length()-1
    supported = [(x,a) for x,a in enumerate(table) if a]
    mids = {}
    for (x,a),(y,b) in combinations(supported,2):
        changed = x ^ y
        if changed.bit_count() >= 3:
            key = changed,x & y
            mids[key] = mids.get(key,0) ^ field.multiply(a,b)
    bad = set()
    for (changed,_),coefficient in mids.items():
        if coefficient:
            sites = [i for i in range(width) if (changed >> i) & 1]
            bad.update(combinations(sites,3))
    return frozenset(bad)


def minimum_reads(triples):
    """Minimum hitting set; return a concrete optimal query list."""
    triples = tuple(map(frozenset,triples))
    sites = sorted(set().union(*triples))
    for size in range(len(sites)+1):
        for chosen in combinations(sites,size):
            if all(row.intersection(chosen) for row in triples):
                return chosen
    raise AssertionError("the full variable set hits every triple")


def contract_site(field,table,position,pair):
    half = len(table)//2
    mask = (1 << position)-1
    out = []
    for y in range(half):
        base = (y & mask) | ((y & ~mask) << 1)
        out.append(field.multiply(table[base],pair[0]) ^
                   field.multiply(table[base | (1 << position)],pair[1]))
    return tuple(out)


def all_true_chart(decorated):
    """Invertible one-site changes on the live helpers of one all-true OR block."""
    count = 3 if decorated else 2
    n = 2*count+1+int(decorated)
    table = [0]*(1 << n)
    for a in range(2):
        for b in range(2):
            w = a*((1 << count)-1) | ((b*((1 << count)-1)) << count) | ((a ^ b) << (2*count))
            for d in ((0,1) if decorated and a != b else ((1-a,) if decorated else (0,))):
                table[w | (d << (2*count+1))] = 1
    return tuple(table)


def isolated_native_score(field, rows, word, anchor, decorated, activities):
    """Evaluate at every printed address given the promised unique raw witness, or None."""
    raw_count = max(abs(v) for row in rows for v in row)
    stride = 3 + int(decorated)
    private_count = 3*stride + 1
    if len(activities) != raw_count + 1 + 5*private_count*len(rows):
        raise ValueError("activity list has the wrong number of physical sites")
    if word is None:
        return 0
    if len(word) != raw_count:
        raise ValueError("raw word has the wrong width")
    score = activities[raw_count][anchor]
    for pair, bit in zip(activities, word):
        score = field.multiply(score, pair[bit])
    offset = raw_count + 1
    for row in rows:
        local = tuple(word[abs(v)-1] ^ (v < 0) for v in row)
        if sum(local) != 1:
            raise ValueError("word violates an original exact-one clause")
        for corner in product((0, 1), repeat=3):
            if sum(corner) == 1:
                continue
            truth = sum((b ^ c) << j for j, (b, c) in enumerate(zip(local, corner)))
            stages = tuple(activities[offset+j*stride:offset+(j+1)*stride] for j in range(3))
            value = block_table(field, anchor, stages)[truth]
            pad = activities[offset + 3*stride]
            score = field.multiply(score, field.multiply(value, pad[0] ^ pad[1]))
            offset += private_count
    return score
