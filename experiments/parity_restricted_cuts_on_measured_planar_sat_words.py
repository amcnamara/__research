"""Acquire equality classes and their residual parities on a measured signed SAT exterior."""

from collections import defaultdict
from itertools import combinations

import networkx as nx

from canceling_unobserved_star_components_in_activity_polynomials import fundamental, indices
from coupled_lane_choices_on_measured_planar_sat_words import MeasuredBankCut
from joining_cyclic_planar_sat_piece_interfaces import NumberedCyclicSAT
from repairing_measured_named_planar_sat_words import MeasuredNativeRepair


def exterior_functionals(repair):
    """Map every changing native site to its nonzero functional on the whole measured kernel."""
    ref = repair.reference
    sites = list(indices(((1 << ref.sites) - 1) ^ ref.pinned))
    _, kernel = fundamental([repair.columns[v] for v in sites])
    signatures = [0] * len(sites)
    for j, word in enumerate(kernel):
        for k in indices(word):
            signatures[k] |= 1 << j
    return {v: sig for v, sig in zip(sites, signatures, strict=True) if sig}


class ParityRestrictedBankCut(MeasuredBankCut):
    def __init__(self, repair, *, max_parities=1):
        if max_parities < 0:
            raise ValueError("the number of permitted phase constraints must be nonnegative")
        self.limit = max_parities
        super().__init__(repair)

    def _coordinate_moves(self, repair):
        supports = defaultdict(int)
        for v, signature in exterior_functionals(repair).items():
            supports[signature] |= 1 << v
        # The first actual site fixes the order of classes under every change of equation basis.
        _, self.checks = fundamental(list(supports))
        if len(self.checks) > self.limit:
            raise ValueError("the recovered phase constraints exceed the specified rank")
        return tuple(supports.values()), True

    def feasible(self, mask):
        return all((mask & row).bit_count() % 2 == 0 for row in self.checks)

    def exterior(self, mask):
        if not self.feasible(mask):
            raise ValueError("the virtual phases violate their measured parity")
        return super().exterior(mask)

    def best_mask(self):
        if not self.checks:
            return super().best_mask()
        network, gauge = self.cut_network()
        n = len(self.moves)
        start, finish = n, n+1
        # The minimum-cardinality far shore gives the inclusionwise minimal minimizer.
        for _, _, data in network.edges(data=True):
            data["capacity"] *= n+1
        for i in range(n):
            old = network.get_edge_data(start, i, {}).get("capacity", 0)
            network.add_edge(start, i, capacity=old + 1)
        pin = 1 + sum(data["capacity"] for _, _, data in network.edges(data=True))
        pins = [choice for size in range(len(self.checks)+1)
                for choice in combinations(range(n), size)]
        best = None
        for inside in pins:
            for outside in pins:
                if not set(inside).isdisjoint(outside):
                    continue
                trial = network.copy()
                for i in inside:
                    trial.add_edge(i, finish, capacity=pin + trial.get_edge_data(i, finish, {}).get("capacity", 0))
                for i in outside:
                    trial.add_edge(start, i, capacity=pin + trial.get_edge_data(start, i, {}).get("capacity", 0))
                _, (_, far) = nx.minimum_cut(trial, start, finish)
                mask = sum((gauge[i] ^ int(i in far)) << i for i in range(n))
                if self.feasible(mask):
                    priced = self.cost(mask), mask
                    if best is None or priced < best:
                        best = priced
        if best is None:
            raise ArithmeticError("no feasible minimal cut appeared at the required pin depth")
        return best[1]


def received_parity_word(printed, pins, observations, *, max_parities=1):
    reader = NumberedCyclicSAT(printed)
    cut = ParityRestrictedBankCut(MeasuredNativeRepair(reader, pins, observations), max_parities=max_parities)
    return cut.complete()
