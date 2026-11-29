"""Guard the four signed corners of each exterior edge and decode a perfect printed word."""

from collections import Counter, defaultdict
from itertools import product

from high_girth_tables_for_balanced_pivot_sources import optimal_word
from recovering_signed_five_row_paths import recover_printed_junctions
from signed_charge_moments_on_euler_pivot_rows import affine_fiber
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word
from small_components_of_the_balanced_exterior import ExteriorComponents


def cell_mask(s, h, bank, guard):
    if guard:
        return (h | ((h ^ (s.bit_count()%2)) << 1)) ^ (1 if bank else 2)
    return s ^ (3 if bank else 0)


def sibling_name(p, s, h, repetition, copies):
    return 1+8*copies*(p-1)+8*repetition+4*h+s


def guarded_rows(ordinary, parents, copies=1):
    """Lift ordered 14+14 parents, adding one guard in each bank. Stream all triples."""
    if parents < 1 or copies < 1:
        raise ValueError("positive parent and replication counts are required")
    pivot_count = 8*parents*copies

    def placed(p, a, b, bank, guard):
        for repetition in range(copies):
            for h,s in product(range(2),range(4)):
                mask = cell_mask(s,h,bank,guard)
                child = sibling_name(p,s,h,repetition,copies)
                yield (-child if bank else child, -a if mask & 1 else a, -b if mask & 2 else b)

    for p,a,b in ordinary:
        if not 1 <= abs(p) <= parents or a <= parents or b <= parents or a == b:
            raise ValueError("a positive exterior pair on distinct old sites is required")
        yield from placed(abs(p),pivot_count+2*a,pivot_count+2*b,int(p<0),False)
    for p in range(1,parents+1):
        for bank in range(2):
            first = pivot_count+1+8*(p-1)+4*bank
            yield from placed(p,first,first+2,bank,True)


def scope(row):
    return tuple(sorted((abs(row[1]),abs(row[2]))))


def mask_at(row):
    a,b = sorted(row[1:],key=abs)
    return int(a < 0)+2*int(b < 0)


def decode_guarded_word(clauses):
    """Identify sibling scopes and solve the exposed ordinary corners over the binary field."""
    model = ExteriorComponents(clauses)
    slots = defaultdict(dict)
    for row in model.rows:
        slots[abs(row[0])][scope(row)] = row
    families = defaultdict(list)
    for p,table in slots.items():
        families[tuple(sorted(table))].append(p)
    sites = sorted({v for keys in families for edge in keys for v in edge})
    index = {v:i for i,v in enumerate(sites)}
    width = len(sites)+2*len(families)
    equations = []
    private = set()
    used_bulk = set()
    groups = []
    for j,(keys,labels) in enumerate(families.items()):
        if len(keys)!=30 or len(labels)%8:
            raise ValueError("the received pivot labels do not form complete sibling families")
        reference = min(labels)
        partitions = {}
        for e in keys:
            parts = defaultdict(list)
            for p in labels:
                parts[mask_at(slots[p][e])].append(p)
            if len(parts)!=4 or len({len(g) for g in parts.values()})!=1:
                raise ValueError("each signed pair must represent all four corners equally")
            partitions[e] = frozenset(frozenset(g) for g in parts.values())
        freq = Counter(partitions.values())
        if sorted(freq.values()) != [2,28]:
            raise ValueError("the two signed guards are not distinguished by their equal-corner classes")
        common = max(freq,key=freq.get)
        bulk = [e for e in keys if partitions[e]==common]
        guards = [e for e in keys if partitions[e]!=common]
        guard_sites = {v for e in guards for v in e}
        if len(guard_sites)!=4 or not private.isdisjoint(guard_sites):
            raise ValueError("the guard pairs must have private endpoints")
        private.update(guard_sites)
        used_bulk.update(v for e in bulk for v in e)
        reps = {mask_at(slots[p][bulk[0]]):p for p in labels}
        xbit = len(sites)+2*j
        for e in bulk:
            reverse = 3 if slots[reference][e][0]<0 else 0
            table = [mask_at(slots[reps[s^reverse]][e]) for s in range(4)]
            if set(table) != {0,1,2,3} or table[3] != (table[0]^table[1]^table[2]):
                raise ValueError("the ordinary sibling corner map must be an affine permutation")
            for i,site in enumerate(e):
                mask = 1 << index[site]
                for k in range(2):
                    if (table[0]^table[1<<k]) >> i & 1:
                        mask |= 1 << (xbit+k)
                equations.append((mask,(table[0]>>i)&1))
        groups.append((labels,bulk,guards))
    if not private.isdisjoint(used_bulk):
        raise ValueError("a guard endpoint also appears in an ordinary pair")
    size,point = affine_fiber(equations,width)
    if not size:
        raise ValueError("no common affine choice of exposed corners")
    exterior = {v:(point >> i) & 1 for v,i in index.items()}
    for labels,bulk,guards in groups:
        active = defaultdict(set)
        for p in labels:
            for e in bulk:
                row = slots[p][e]
                actual = exterior[e[0]]+2*exterior[e[1]]
                if actual == mask_at(row):
                    active[p].add(row[0]<0)
        for guard_values in product(range(4),repeat=2):
            fits = True
            for p in labels:
                banks = active[p] | {slots[p][e][0]<0 for e,value in zip(guards,guard_values)
                                     if mask_at(slots[p][e]) == value}
                if len(banks)>1:
                    fits = False
                    break
            if fits:
                for (a,b),value in zip(guards,guard_values):
                    exterior[a] = value&1
                    exterior[b] = value>>1
                break
        else:
            raise ValueError("no filling of the two received guard pairs completes the family")
    word = optimal_word(model.rows,exterior)
    if any(all(word[abs(v)] == (v<0) for v in row) for row in model.rows):
        raise ArithmeticError("the recovered corner and pivot choices fail an ordinary clause")
    return word


def decoded_native_word(printed):
    printed = tuple(tuple(row) for row in printed)
    rows,decoration,mapping = recover_printed_junctions(printed)
    return _physical_word(printed,rows,decoration,mapping,decode_guarded_word(rows),0)
