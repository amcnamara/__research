"""Fix pivot orientations by observable exterior signatures, then solve the remaining binary rows."""

from itertools import product

from choosing_pivot_polarities_before_exterior_pairs import named_two_sat
from exterior_pair_waves_before_pivot_repair import role_rows
from gaussian_witnesses_on_signed_ordinary_triples import loss
from hidden_even_exterior_marks_on_expanding_pivots import star_matrix
from recovering_signed_five_row_paths import recover_printed_junctions
from shared_quantum_phases import homogeneous_kernel
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word


def profiles(grouped):
    """Alternate observable signed-bank profiles and repeated unsigned star checks."""
    names,masks = star_matrix(grouped)
    basis = homogeneous_kernel(len(names),tuple(masks.values()))
    dims = [len(basis)]
    previous = dict.fromkeys(grouped,0)
    while True:
        signatures = {v:sum(((w>>i)&1)<<j for j,w in enumerate(basis)) for i,v in enumerate(names)}
        labels,groups,phases = {},{},{}
        for pivot,rows in grouped.items():
            banks = [[],[]]
            for p,a,b in rows:
                pair = tuple(sorted((signatures[abs(a)],signatures[abs(b)])))
                banks[p<0].append(pair)
            plus,minus = (tuple(sorted(bank)) for bank in banks)
            key = previous[pivot],min(plus,minus),max(plus,minus)
            groups[pivot] = labels.setdefault(key,len(labels))
            phases[pivot] = None if plus==minus else int(plus>minus)
        first = {}
        equations = [mask^first.setdefault(groups[p],mask) for p,mask in masks.items()]
        refined = homogeneous_kernel(len(names),equations)
        if len(refined)==len(basis):
            break
        if len(refined)<len(basis):
            raise ArithmeticError("a refined pivot partition lost a coherent direction")
        previous,basis = groups,refined
        dims.append(len(basis))
    # A symmetric profile has no identifiable pivot gauge. Price each such site separately.
    choices,result = {},{}
    for p,c in groups.items():
        phase = phases[p]
        key = ("tie",p) if phase is None else ("group",c)
        result[p] = choices.setdefault(key,len(choices)),phase or 0
    return result,signatures,tuple(dims)


def construct(rows,budget_power=1):
    if not isinstance(budget_power,int) or budget_power<0:
        raise ValueError("expected a fixed nonnegative enumeration exponent")
    grouped = role_rows(rows)
    data,sites,_ = profiles(grouped)
    count = 1+max(c for c,_ in data.values())
    if 1<<count>2*len(rows)**budget_power:
        return None
    for values in product(range(2),repeat=count):
        pivots = {p:values[c]^g for p,(c,g) in data.items()}
        active = [(a,b) for star in grouped.values() for p,a,b in star if pivots[abs(p)]==(p<0)]
        ext = named_two_sat(sites,active)
        if ext is not None:
            word = pivots|ext
            if loss(rows,word):
                raise ArithmeticError("oriented binary solution failed the source")
            return word,count
    return None


def construct_printed(printed,budget_power=1):
    source,decorated,mapping = recover_printed_junctions(printed)
    solved = construct(source,budget_power)
    if solved is None:
        return None
    raw,count = solved
    return _physical_word(printed,source,decorated,mapping,raw,0),count
