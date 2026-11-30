"""Keep the received 2-SAT bank choices fixed and price the two complete words."""

from collections import Counter, defaultdict
from dataclasses import dataclass

from bank_conflicts_on_received_numbered_sat_stars import first_orientation, signed_banks
from choosing_pivot_polarities_before_exterior_pairs import forest_word, pair_clauses, parity_error
from direct_native_costs_on_pooled_numbered_sat_stars import ordered_star_signature, pool_stars
from fitting_numbered_sat_quartets_on_exterior_pair_blocks import PairBlocks
from gaussian_witnesses_on_signed_ordinary_triples import loss
from numbering_and_sibling_pairs_on_both_native_sat_printers import full_block_quotients, record_from_native
from ordered_connected_words_from_weighted_signed_cuts import block_lengths
from replaying_cut_orientations_on_the_numbered_folded_quotient import lift_literal_word
from weak_starts_from_the_signed_pivot_pair_quotient import minimum_block


@dataclass
class BlockPrice:
    exterior: dict
    cost: int
    active_weight: int
    discarded_weight: int
    largest_selector_count: int
    exact: bool


def price_fixed_banks(factors, orientation, *, exact_limit=0):
    """Keep the two heaviest selector groups per block. Optionally solve small blocks exactly."""
    by_edge = defaultdict(list)
    sites = set()
    for (p, a, b), (side, forbidden, weight) in factors.items():
        sites.update((a, b))
        if orientation[-p] == side:
            by_edge[a, b].append((-p, 1 ^ forbidden, weight))
    blocks = PairBlocks(by_edge)
    terms = [[] for _ in blocks.sites]
    for edge, entries in sorted(by_edge.items()):
        terms[blocks.edge_block[edge]].extend((*edge, p, bit, w) for p, bit, w in entries)

    relative = {}
    active_weight = discarded_weight = largest = total_cost = 0
    exact = True
    for vertices, bits, entries in zip(blocks.sites, blocks.bits, terms, strict=True):
        weights = Counter()
        for _, _, p, _, w in entries:
            weights[p] += w
        largest = max(largest, len(weights))
        kept = set(sorted(weights, key=lambda p: (-weights[p], p))[:2])
        discarded = sum(w for p, w in weights.items() if p not in kept)
        active_weight += weights.total()
        discarded_weight += discarded
        edges = [(a, b if bit else -b) for a, b, p, bit, _ in entries if p in kept]
        local = dict.fromkeys(vertices, 0)
        local.update(forest_word(edges))
        if parity_error(edges, local):
            raise ValueError("the selected one or two banks conflict on a received block")
        cost = sum(w for a, b, _, bit, w in entries if local[a] ^ local[b] != bit)
        if cost and len(vertices) <= exact_limit:
            demands = defaultdict(Counter)
            for a, b, _, bit, w in entries:
                demands[a, b][bit] += w
            local, cost = minimum_block(vertices, demands)
        elif cost:
            exact = False
        if cost > discarded:
            raise ArithmeticError("the two protected groups failed their edge-weight bound")
        total_cost += cost
        for v, j in zip(vertices[1:], bits, strict=True):
            relative[j] = local[v] ^ local[vertices[0]]
    word = dict.fromkeys(sites, 0)
    word.update(blocks.lift(relative))
    checked = sum(w for (a, b), terms_on_edge in by_edge.items()
                  for _, bit, w in terms_on_edge if word[a] ^ word[b] != bit)
    if checked != total_cost:
        raise ArithmeticError("the block extensions changed a priced edge")
    return BlockPrice(word, checked, active_weight, discarded_weight, largest, exact)


def physical_bank_word(stars, coordinates, orientation):
    """Recover the physical pivot bits of the specified ordered-signature word."""
    signatures = {p: ordered_star_signature(star, coordinates) for p, star in stars.items()}
    ids = {s: i for i, s in enumerate(sorted(set(signatures.values())), 1)}
    return {p: orientation[ids[s]] for p, s in signatures.items()}


@dataclass
class FixedBankPair:
    length: int
    orientation: dict
    pivots: dict
    price: BlockPrice
    costs: tuple
    words: tuple


def numbered_block_completions(printed, *, lengths=None, exact=False):
    """Yield fixed-pivot completions for the original binary choice on each valid divisor."""
    printed = tuple(printed)
    source, decorated = record_from_native(printed)
    stars = {s.pivot: source.rows[30*j:30*j+30] for j, s in enumerate(source.stars)}
    exterior_sites = {abs(v) for row in source.rows for v in row[1:]}
    physical = {abs(v): abs(v) for row in printed for v in row}
    cap = max(2, len(stars).bit_length()-1) if exact else 0
    for length, q in full_block_quotients(source, block_lengths(len(stars)) if lengths is None else lengths):
        factors = pool_stars(((star, 1) for star in stars.values()), q.coordinates, keep_bank_order=True)
        sides = signed_banks(factors)
        orientation = first_orientation({p for p, _ in sides}, pair_clauses(sides))
        if orientation is None:
            continue
        price = price_fixed_banks(factors, orientation, exact_limit=cap)
        pivots = physical_bank_word(stars, q.coordinates, orientation)
        outputs = []
        for flip in (0, 1):
            raw = dict(pivots)
            for v in exterior_sites:
                t, gauge = q.coordinates[v]
                raw[v] = price.exterior[t] ^ gauge ^ flip
            outputs.append(lift_literal_word(printed, source.rows, decorated, physical, raw,
                                              loss(source.rows, raw)))
        costs = tuple(c for _, c in outputs)
        if sum(costs) != price.cost or price.active_weight != 15*len(stars):
            raise ArithmeticError("the two fixed-pivot native costs disagree with the active graph")
        yield FixedBankPair(length, orientation, pivots, price, costs, tuple(w for w, _ in outputs))
