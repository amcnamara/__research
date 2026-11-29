"""Learn signed exterior cuts from sampled pivot labels and reoptimize the native word."""

from collections import Counter
from dataclasses import dataclass

from conditional_implication_moments import solve_gf2
from gaussian_witnesses_on_signed_ordinary_triples import loss
from high_girth_tables_for_balanced_pivot_sources import optimal_word
from recovering_signed_five_row_paths import recover_printed_junctions
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word
from small_components_of_the_balanced_exterior import ExteriorComponents


@dataclass
class FittedWord:
    word: dict
    training_errors: int
    native_loss: int
    cut_rank: int


def fit_certified_active_rows(model, labels):
    """Use only exact opposite pairs from the sampled active banks, on components of any size."""
    if not labels.keys() <= model.pivots or any(bit not in (0, 1) for bit in labels.values()):
        raise ValueError("expected certified Boolean pivot labels")
    sites = sorted(v for component in model.sites.values() for v in component)
    position = {v:i for i,v in enumerate(sites)}
    equations = (
        ((1<<position[abs(a)]) ^ (1<<position[abs(b)]), 1 ^ (a<0) ^ (b<0))
        for p,a,b in model.rows if abs(p) in labels and labels[abs(p)]==(p<0)
    )
    bits = solve_gf2(equations)
    if bits is None:
        return None
    exterior = {v:(bits>>i)&1 for i,v in enumerate(sites)}
    choices = [optimal_word(model.rows,exterior),
               optimal_word(model.rows,{v:1-b for v,b in exterior.items()})]
    return min(choices,key=lambda word:loss(model.rows,word))


def component_fit(model, labels, *, width_allowance=24):
    """Minimize observed odd-row errors over cuts of each received exterior component."""
    if not labels.keys() <= model.pivots or any(bit not in (0, 1) for bit in labels.values()):
        raise ValueError("supply Boolean labels on some of the observed pivot sites")
    if type(width_allowance) is not int or width_allowance < 0:
        raise ValueError("the extra width allowance must be a nonnegative integer")
    width_limit = len(model.rows).bit_length() + width_allowance
    if any(len(sites)-1 > width_limit for sites in model.sites.values()):
        raise ValueError("the received component exceeds the polynomial enumeration limit")
    exterior = {}
    training_errors = cut_rank = 0
    for component, sites in model.sites.items():
        positions = {v:i for i,v in enumerate(sites)}
        demands = Counter()
        for p,a,b in model.by_component[component]:
            if abs(p) in labels:
                mask = (1 << positions[abs(a)]) ^ (1 << positions[abs(b)])
                request = 1 ^ labels[abs(p)] ^ (p<0) ^ (a<0) ^ (b<0)
                demands[mask,request] += 1
        # Complementing every bit in a component preserves all of its comparison values.
        cut_rank += len(sites)-1
        best_error = demands.total()+1
        best_bits = 0
        for bits in range(0,1 << len(sites),2):
            errors = sum(weight for (mask,request),weight in demands.items()
                         if (bits & mask).bit_count()%2 != request)
            if errors < best_error:
                best_error, best_bits = errors, bits
                if not errors:
                    break
        training_errors += best_error
        exterior.update({v:(best_bits>>i)&1 for i,v in enumerate(sites)})
    raw = optimal_word(model.rows,exterior)
    return FittedWord(raw,training_errors,loss(model.rows,raw),cut_rank)


def complete_from_pivot_labels(printed, labels, *, width_allowance=24):
    """Recover the received compact components and return an assignment on all physical sites."""
    printed = tuple(map(tuple,printed))
    rows, decorated, mapping = recover_printed_junctions(printed)
    model = ExteriorComponents(rows)
    observed = {v:labels[abs(mapping[v])] ^ (mapping[v]<0)
                for v in model.pivots if abs(mapping[v]) in labels}
    if len(observed) != len(labels):
        raise ValueError("some supplied names are not pivots of the recovered source")
    result = component_fit(model,observed,width_allowance=width_allowance)
    physical = _physical_word(printed,rows,decorated,mapping,result.word,result.native_loss)
    return FittedWord(physical,result.training_errors,result.native_loss,result.cut_rank)
