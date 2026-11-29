"""Price replicated pair laws on a high-girth table and recover its disclosed exterior word."""

from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import permutations, product
from math import prod

import networkx as nx

from high_girth_tables_for_balanced_pivot_sources import (
    lift_table, optimal_word, ordinary_rows, sample_table, trim_table,
)
from critical_bias_of_independent_exterior_components import bank_cost
from polarizing_a_subset_of_the_named_pivots import MarkedPivots
from recovering_signed_five_row_paths import recover_printed_junctions
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word
from small_components_of_the_balanced_exterior import ExteriorComponents


def ordered_stars(rows):
    by_pivot = defaultdict(lambda: ([],[]))
    for p,a,b in rows:
        by_pivot[abs(p)][p<0].append((a,b))
    packed = []
    for p in sorted(by_pivot):
        pos,neg = by_pivot[p]
        if len(pos)!=len(neg) or not pos:
            raise ValueError("balanced nonempty pivot banks are required")
        banks = [sorted(side,key=lambda edge:tuple(map(abs,edge))) for side in (pos,neg)]
        packed.append(tuple(v for side in banks for edge in side for v in edge))
    return packed


def class_menus(slots):
    """Three class products and the two needed expectations at every signed pair."""
    if slots<2 or slots%2:
        raise ValueError("the two banks must have the same positive size")
    half = slots//2
    menus = [("middle",)*slots, ("low",)*half+("nonzero",)*half,
             ("nonzero",)*half+("low",)*half]
    for i in range(slots):
        for feature in ("low","rate"):
            menus.append(("one",)*i+(feature,)+("one",)*(slots-1-i))
    return tuple(menus)


def basis_counts(hits, samples):
    """All rounded-coordinate probabilities use denominator 3*samples."""
    if not 0<=hits<=samples or samples<1:
        raise ValueError("invalid replicated hit count")
    low = 3*max(0,samples-4*hits)
    upper = max(0,4*hits-samples)
    scale = 3*samples
    return {"one":scale,"low":low,"nonzero":scale-low,"middle":scale-low-upper,"rate":3*hits}


def menu_differences(addresses, size, samples, labels, menus):
    """Exact addressed minus independent-index expectation for fixed replica labels."""
    slots = len(labels)//2
    if not addresses or slots==0 or len(labels)!=2*slots or min(size,samples)<1:
        raise ValueError("nonempty paired positions and positive sizes required")
    if any(len(side)!=size or any(x<0 or x.bit_length()>samples for x in side) for side in labels):
        raise ValueError("each site must carry a bit string of the specified length")
    if any(len(row)!=2*slots or any(not 0<=i<size for i in row) for row in addresses):
        raise ValueError("invalid tuple of clone indices")
    cells = [[basis_counts((a&b).bit_count(),samples) for a in labels[2*j] for b in labels[2*j+1]]
             for j in range(slots)]
    indexed = [tuple(k*size+l for k,l in zip(row[::2],row[1::2])) for row in addresses]
    result = []
    for menu in menus:
        factors = [[cell[key] for cell in pair] for pair,key in zip(cells,menu,strict=True)]
        full = Fraction(prod(sum(pair) for pair in factors),size**(2*slots))
        local = Fraction(sum(prod(f[i] for f,i in zip(factors,row)) for row in indexed),len(indexed))
        result.append((local-full)/(3*samples)**slots)
    return tuple(result)


def replica_discrepancy(addresses, size, samples):
    arity = len(addresses[0])
    menus = class_menus(arity//2)
    labels = tuple(product(range(1<<samples),repeat=size))
    return max(abs(d) for sides in product(labels,repeat=arity)
               for d in menu_differences(addresses,size,samples,sides,menus))


def find_rate_palette(size, arity, colors, layers, radius, keep, samples, tolerance):
    """Finite deterministic search for a trimmed table certified on all replica labelings."""
    if min(size,arity,colors,layers,keep,samples)<1 or arity%4 or radius<0 or tolerance<0:
        raise ValueError("invalid signed palette parameters")
    if keep>size*layers:
        raise ValueError("more tuples requested than the number of addresses")
    orders = tuple(permutations(range(size)))
    for columns in product(orders,repeat=arity*colors*layers):
        it = iter(columns)
        groups = [[[next(it) for _ in range(arity)] for _ in range(layers)] for _ in range(colors)]
        clean = trim_table(sample_table(groups),radius)
        if len(clean[0])<keep:
            continue
        clean = [rows[:keep] for rows in clean]
        if all(replica_discrepancy(rows,size,samples)<=tolerance for rows in clean):
            return clean
    return None


def lift_guarded_rows(rows, table, size):
    return ordinary_rows(lift_table(ordered_stars(rows),table,size))


def join_and_tag(core, half=15):
    """Join components and append one signed clue at every retained exterior site."""
    core = list(core)
    if not core or half<2:
        raise ValueError("nonempty core and at least two rows per bank required")
    exterior = Counter(abs(v) for _,a,b in core for v in (a,b))
    graph = nx.Graph()
    graph.add_edges_from((abs(p),abs(v)) for p,a,b in core for v in (a,b))
    joins = [min(v for v in group if v in exterior) for group in nx.connected_components(graph)]
    fresh = max(graph)+1
    rows = list(core)

    def attach(old):
        nonlocal fresh
        p = fresh
        fresh += 1
        for i in range(2*half):
            if i<len(old):
                a = old[i]
                exterior[a] += 1
            else:
                a = fresh
                fresh += 1
            rows.append((p if i<half else -p,a,fresh))
            fresh += 1

    for a,b in zip(joins,joins[1:]):
        attach((a,b))
    for site in sorted(exterior):
        number = 2 if exterior[site]+1==2*half else 1
        for _ in range(number):
            attach((site,))
    return rows


def decode_tagged_word(clauses, half=15):
    model = ExteriorComponents(clauses,half)
    by_pivot = defaultdict(list)
    degrees = Counter(abs(v) for _,a,b in model.rows for v in (a,b))
    word = {}
    for p,a,b in model.rows:
        by_pivot[abs(p)].extend((a,b))
        for v in (a,b):
            if degrees[abs(v)]==1:
                word[abs(v)] = int(v>0)
    for signed in by_pivot.values():
        used = [v for v in signed if degrees[abs(v)]>1]
        if len(used)==1:
            v, = used
            value = int(v>0)
            if word.setdefault(abs(v),value)!=value:
                raise ValueError("a site's two signed tags disagree")
        elif len(used) not in (2,4*half):
            raise ValueError("a pivot has an unrecognized number of retained exterior sites")
    if set(word)!=set(degrees):
        raise ValueError("some retained sites have no signed tag")
    result = optimal_word(model.rows,word)
    if any(all(result[abs(v)]==(v<0) for v in row) for row in model.rows):
        raise ValueError("the word determined by the signed tags fails a clause")
    return result


def decode_native_tagged_word(printed):
    printed = tuple(map(tuple,printed))
    rows,decorated,mapping = recover_printed_junctions(printed)
    return _physical_word(printed,rows,decorated,mapping,decode_tagged_word(rows),0)


@lru_cache(maxsize=2048)
def parity_column(label):
    if not 0<label<2048:
        raise ValueError("a column needs a nonzero eleven-bit index")
    return sum(((seed&label).bit_count()%2)<<seed for seed in range(2048))


def packing_columns(parent_rows, parents, marked):
    """An exact list of 2,048 named words for the guarded packing, stored by site."""
    model = ExteriorComponents(parent_rows,14)
    law = MarkedPivots(model,marked)
    if law.leaks or set(range(1,parents+1))!=model.pivots:
        raise ValueError("a feasible set of marks and the original parent numbering are required")
    full = (1<<2048)-1
    columns = {}
    for sites in model.sites.values():
        roots = sorted({law.root[v] for v in sites})
        labels = {root:i+1 for i,root in enumerate(roots)}
        for v in sites:
            columns[8*parents+2*v] = parity_column(labels[law.root[v]]) ^ (full if law.base[v] else 0)
    biased = sum(int(seed%8<3)<<seed for seed in range(2048))
    for p in model.pivots:
        for b in range(2):
            v = 8*parents+1+8*(p-1)+4*b
            if p in law.marked:
                columns[v] = biased
                columns[v+2] = biased ^ (full if law.orientation[p]^b else 0)
            else:
                columns[v],columns[v+2] = parity_column(1),parity_column(2)
    return columns


def list_price(model, columns, count):
    if count<1 or any(col<0 or col.bit_length()>count for col in columns.values()):
        raise ValueError("invalid common list of exterior assignments")
    if any(len(rs)!=len({abs(p) for p,_,_ in rs}) for rs in model.by_component.values()):
        raise ValueError("different rows at a pivot must use different exterior components")
    full = (1<<count)-1
    banks = defaultdict(lambda:([],[]))
    deficit = Fraction(0)
    for p,a,b in model.rows:
        x = columns[abs(a)] ^ (full if a>0 else 0)
        y = columns[abs(b)] ^ (full if b>0 else 0)
        q = Fraction((x&y).bit_count(),count)
        banks[abs(p)][p<0].append(q)
        deficit += max(0,Fraction(1,4)-q)
    price = sum(bank_cost(tuple(sorted(pos)),tuple(sorted(neg))) for pos,neg in banks.values())
    return deficit/len(model.rows),price/len(model.rows)


def list_component_banks(model, columns, count):
    """Give the common list to the existing exact conditional-expectation word routine."""
    tables = {}
    for key,sites in model.sites.items():
        atoms = Counter(sum(((columns[v]>>seed)&1)<<i for i,v in enumerate(sites))
                        for seed in range(count))
        tables[key] = tuple((x,Fraction(n,count)) for x,n in atoms.items())
    return tables
