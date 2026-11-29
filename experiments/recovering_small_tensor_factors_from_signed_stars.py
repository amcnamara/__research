"""Recover a product of small Pauli geometries and an actual Boolean assignment from anonymous clauses."""

from collections import Counter, defaultdict
from itertools import combinations

from exterior_pair_waves_before_pivot_repair import role_rows
from inferring_pauli_operators_from_signed_clause_parities import infer
from recovering_signed_five_row_paths import recover_printed_junctions
from rounding_named_pauli_clause_measurements import multiply,ordinary_loss,symplectic
from rounding_products_of_contextual_pauli_lines import construct
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word


def connected_components(points,edges):
    remaining = set(points)
    result = []
    while remaining:
        root = min(remaining)
        remaining.remove(root)
        seen = {root}
        todo = [root]
        while todo:
            a = todo.pop()
            for b in edges[a]&remaining:
                remaining.remove(b)
                seen.add(b)
                todo.append(b)
        result.append(seen)
    return result


def point_coordinates(points,anticommutes):
    """Read the four symplectic coordinates from a 15-point component's commutations."""
    if len(points)!=15:
        raise ValueError("expected the full nonzero two-qubit point set")
    basis = []
    remaining = set(points)
    for _ in range(2):
        if not remaining:
            raise ValueError("too few local directions")
        a = min(remaining)
        candidates = [b for b in remaining if anticommutes(a,b)]
        if not candidates:
            raise ValueError("a local symplectic pair is missing")
        b = min(candidates)
        basis.append((a,b))
        remaining = {v for v in remaining if not anticommutes(v,a) and not anticommutes(v,b)}
    def address(v):
        return sum((int(anticommutes(v,b))<<(i+2)) | (int(anticommutes(v,a))<<i)
                   for i,(a,b) in enumerate(basis))
    labels = {v:address(v) for v in points}
    if set(labels.values())!=set(range(1,16)):
        raise ValueError("the recovered coordinates do not give the 15 local axes")
    if any(symplectic(labels[a],labels[b],2)!=anticommutes(a,b) for a,b in combinations(points,2)):
        raise ValueError("the recovered coordinates alter a local commutation")
    return address


def recover_from_commutations(width,operators):
    """Identify pure points by degrees among DISTINCT commutation signatures on the full dictionary."""
    axes = sorted({a for a,_ in operators.values()})
    signatures = {a:sum(symplectic(a,b,width)<<j for j,b in enumerate(axes)) for a in axes}
    representatives = {sig:a for a,sig in signatures.items() if sig}
    if not representatives:
        raise ValueError("there are no noncentral point signatures")
    points = set(representatives)
    def anti(a,b):
        return bool(a and b and symplectic(representatives[a],representatives[b],width))
    edges = {a:{b for b in points if anti(a,b)} for a in points}
    minimum = min(map(len,edges.values()))
    pure = {a for a in points if len(edges[a])==minimum}
    components = connected_components(pure,edges)
    n = len(components)
    if n<3 or len(points)!=15*n+225*n*(n-1)//2:
        raise ValueError("the complete one- and two-factor point set is missing")
    charts = [point_coordinates(block,anti) for block in components]
    by_sig = {s:tuple(chart(s) for chart in charts) for s in points|{0}}
    if len(set(by_sig.values()))!=len(by_sig) or any(sum(v!=0 for v in a)>2 for a in by_sig.values()):
        raise ValueError("the inferred factors do not reproduce the two-factor dictionary")
    return {v:by_sig[signatures[a]] for v,(a,_) in operators.items()}


def module_coordinates(relations):
    """A pure name lies in three local lines. Each mixed name has one defining product in this list."""
    degrees = Counter(v for scope in relations for v in scope)
    pure = {v for v,degree in degrees.items() if degree>1}
    relatives = {v:set() for v in pure}
    cross = {}
    for scope in relations:
        raw = set(scope)
        inner = raw&pure
        if len(inner)==3:
            for v in scope:
                relatives[v].update(raw-{v})
        elif len(inner)==2:
            cross[(raw-inner).pop()] = tuple(inner)
        else:
            raise ValueError("unrecognized local product relation")
    blocks = connected_components(pure,relatives)
    labels = {v:[0]*len(blocks) for v in pure}
    for i,block in enumerate(blocks):
        chart = point_coordinates(block,lambda a,b:a!=b and b not in relatives[a])
        for v in block:
            labels[v][i] = chart(v)
    for v,(a,b) in cross.items():
        if any(i and j for i,j in zip(labels[a],labels[b])):
            raise ValueError("a declared mixed point lies in one factor")
        labels[v] = [i^j for i,j in zip(labels[a],labels[b])]
    return {v:tuple(d) for v,d in labels.items()}


def from_matching_calibration(groups):
    signatures = defaultdict(set)
    for rows in groups.values():
        matching = frozenset(tuple(sorted((abs(a),abs(b)))) for _,a,b in rows)
        scope = frozenset(x for pair in matching for x in pair)
        signatures[scope].add(matching)
    candidates = [scope for scope,matchings in signatures.items() if len(matchings)>=4]
    for anchors in candidates:
        copies = {}
        defining = []
        for scope,matchings in signatures.items():
            overlap = scope&anchors
            if not overlap or overlap==anchors:
                continue
            if len(overlap)!=29:
                break
            for matching in matchings:
                primary = [(a,b) for a,b in matching if a not in anchors and b not in anchors]
                if len(primary)!=1:
                    break
                a,b = primary[0]
                chart = frozenset(scope-anchors-{a,b})
                defining.append((a,b,min(chart)))
                if any(copies.setdefault(v,min(chart))!=min(chart) for v in chart):
                    break
            else:
                continue
            break
        else:
            if not defining or any(v not in copies for a,b,_ in defining for v in (a,b)):
                continue
            relations = {tuple(sorted((copies[a],copies[b],c))) for a,b,c in defining}
            try:
                named = module_coordinates(relations)
            except ValueError:
                continue
            zero = (0,)*len(next(iter(named.values())))
            directions = {v:zero for v in anchors}
            directions.update({v:named[c] for v,c in copies.items()})
            for p,rows in groups.items():
                if any(abs(x) not in directions for _,a,b in rows for x in (a,b)):
                    break
                sums = {tuple(x^y for x,y in zip(directions[abs(a)],directions[abs(b)])) for _,a,b in rows}
                if len(sums)!=1:
                    break
                directions[p] = sums.pop()
            else:
                return directions
    raise ValueError("no matching calibration decoded")


def solve_signs(rows,directions):
    index = {v:i for i,v in enumerate(sorted(directions))}
    equations = {}
    for row in rows:
        a,b,c = [directions[abs(v)] for v in row]
        if any(x^y!=z for x,y,z in zip(a,b,c)):
            raise ValueError("decoded incidence does not preserve the unsigned relations")
        phase = sum(multiply(i,j,2) for i,j in zip(a,b))%4
        if phase%2:
            raise ValueError("decoded directions anticommute on a row")
        target = 1^(sum(v<0 for v in row)&1)^(phase//2)
        mask = sum(1<<index[abs(v)] for v in row)
        while mask:
            j = mask.bit_length()-1
            if j not in equations:
                equations[j] = mask,target
                break
            previous,h = equations[j]
            mask ^= previous
            target ^= h
        if not mask and target:
            raise ValueError("the recovered direction signs have inconsistent products")
    bits = 0
    for j,(mask,h) in sorted(equations.items()):
        if (mask&bits).bit_count()%2!=h:
            bits |= 1<<j
    return {v:(d,(bits>>index[v])&1) for v,d in directions.items()}


def recover_word(clauses):
    groups = role_rows(clauses)
    try:
        directions = from_matching_calibration(groups)
        table = solve_signs(clauses,directions)
    except ValueError:
        inferred = infer(clauses)
        if inferred is None:
            return None
        try:
            directions = recover_from_commutations(*inferred)
            table = solve_signs(clauses,directions)
        except ValueError:
            return None
    width = len(next(iter(directions.values())))
    word,price = construct(clauses,(2,)*width,table)
    before = ordinary_loss(clauses,word)
    for p,rows in groups.items():
        failed = [0,0]
        for lit,a,b in rows:
            if not (word[abs(a)]^(a<0)) and not (word[abs(b)]^(b<0)):
                failed[lit<0] += 1
        word[p] = int(failed[1]<failed[0])
    after = ordinary_loss(clauses,word)
    if after>before:
        raise ArithmeticError("optimizing the pivot increased the original loss")
    return word,width,price,before


def recover_printed_word(printed):
    source,decorated,mapping = recover_printed_junctions(printed)
    result = recover_word(source)
    if result is None:
        return None
    word,width,price,before = result
    return _physical_word(printed,source,decorated,mapping,word,ordinary_loss(source,word)),width,price,before
