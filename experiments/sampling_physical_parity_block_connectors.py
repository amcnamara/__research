"""Full physical draws with one observable connector per disjoint local parity table."""

from fractions import Fraction as F
from functools import lru_cache
from itertools import product

from disjoint_xor_parity_blocks import DisjointParityStage
from sampling_zero_valid_physical_parity_tables import ObservedParityPath, checked_tables, table_index
from short_support_physical_parity_tables import DampedParityPath, minimum_feasible_word
from xor_output_parity_path import ParityPath, from_parity_clauses


def slice_minima(patterns):
    """Minimum complete local weight in the two connector slices. None denotes an empty slice."""
    return tuple(min((sum(p) for p in patterns if p[0] == x), default=None) for x in (0, 1))


def translate_tables(tables, baseline):
    result = []
    for scope, allowed in tables:
        shift = table_index(scope, baseline)
        translated = sum(1 << (state ^ shift) for state in range(1 << len(scope)) if allowed >> state & 1)
        result.append((scope, translated))
    return result


class ConnectorGas(ObservedParityPath):
    """A fixed connector word leaves disjoint physical blocks with all interior parities summed."""

    def __init__(self, raw, edges, options, exposed, tables, pins, baseline):
        source = raw.stage
        copies = len(source.edge_groups[0])
        scopes = [tuple(source.scopes[e] for e in group) for group in edges]
        positions = {block: i for i, block in enumerate(exposed)}

        def stage_at(word):
            conditions = []
            for block, (scope, patterns) in enumerate(zip(scopes, options)):
                if word is not None and block in positions:
                    x = (word >> positions[block]) & 1
                    patterns = tuple(p for p in patterns if p[0] == x)
                conditions.append((scope, patterns))
            return DisjointParityStage(source.source, conditions, copies)

        st = stage_at(None)
        self._prepare_host(ParityPath(raw.body, st), tables, [st.zones[i] for i in exposed], pins, baseline)
        self.fixed = lru_cache(maxsize=8)(stage_at)
        self.work_groups = tuple(source.edge_groups[edges[block][0]] for block in exposed)
        self.phase_odds = []
        for b in (0, 1):
            odds = []
            for i in self.free:
                block = exposed[i]
                weights = st.reference_pattern_weights(block, b)
                zero, one = (sum(w for w, p in zip(weights, st.patterns[block]) if p[0] == v)
                             for v in (0, 1))
                odds.append(one/zero)
            self.phase_odds.append(odds)

    def odd_odds(self, phase):
        return self.phase_odds[phase]


class ConnectedParityBlocks(DampedParityPath):
    """The first coordinate of a local table is its connector. Outside tables only read these."""

    def __init__(self, raw, local_tables, connector_tables):
        self.local = raw
        self.path = None
        st = raw.stage
        k = len(st.edge_groups)
        blocks = list(checked_tables(k, local_tables))
        used = set()
        for scope, _ in blocks:
            if len(scope) > 3 or used.intersection(scope):
                raise ValueError("local tables must be disjoint and contain at most three parities")
            used.update(scope)
        blocks.extend(((e,), 3) for e in range(k) if e not in used)
        external = checked_tables(k, connector_tables)
        read = {e for scope, _ in external for e in scope}
        if not read <= {scope[0] for scope, _ in blocks}:
            raise ValueError("external tables can read only the first site of each local block")
        exposed = [i for i, (scope, _) in enumerate(blocks) if scope[0] in read]
        self.connector_edges = tuple(blocks[i][0][0] for i in exposed)
        index = {edge: i for i, edge in enumerate(self.connector_edges)}
        core = [(tuple(index[e] for e in scope), mask) for scope, mask in external]
        options = []
        for scope, mask in blocks:
            patterns = tuple(p for z, p in enumerate(product((0, 1), repeat=len(scope)))
                             if mask >> z & 1 and all(st.targets[e] in (None, v) for e, v in zip(scope, p)))
            if not patterns:
                return
            options.append(patterns)
        preferred = 0
        pins = {}
        for i, block in enumerate(exposed):
            zero, one = slice_minima(options[block])
            default = int(zero is None or (one is not None and one < zero))
            preferred |= default << i
            if zero is None or one is None:
                pins[i] = default
        changes = minimum_feasible_word(len(exposed), translate_tables(core, preferred), dict.fromkeys(pins, 0))
        if changes is None:
            return
        self.preferred = preferred
        edges = [scope for scope, _ in blocks]
        path = ConnectorGas(raw, edges, options, exposed, core, pins, preferred ^ changes)
        self.path = path
        # Triples use less than 0.109722 of the 1/8 physical bound and a spacer sees at most two markers.
        degree = max((sum(u >= path.physical_count for u in path.ports[v]) for v in path.vertex.values()), default=0)
        site_rate = min(F(1, 256), F(1, 16*(1+degree)))
        # Whenever the entire host fits within 1/8, its total certifies a larger local budget.
        physical_sum = st.base.n*path.selector_rate + len(st.base.letters)*st.theta
        site_rate = max(site_rate, (F(1, 8)-physical_sum)/max(1, len(path.free)))
        worst = [max(pair) for pair in zip(path.odds(0), path.odds(1))]
        path.damped_sites = sum(1 << i for i, r in zip(path.free, worst) if r > site_rate)
        self.weight = path.damped_sites.bit_count()
        self.cap = min([F(1)] + [site_rate/r for r in worst if r > site_rate])


def from_connector_clauses(clauses, spacer, demand_after, local_tables, connector_tables,
                           parent_pins=None, parity_pins=None, demand_step=None):
    """Both table lists name original physical edges by unordered pairs of printed parent IDs."""
    raw = from_parity_clauses(clauses, spacer, demand_after, parity_pins or {}, parent_pins, demand_step)
    names = {frozenset(raw.body.parent_ids[j] for j in raw.stage.scopes[i]): i
             for i in range(len(raw.stage.edge_groups))}

    def internal(tables):
        return [(tuple(names[frozenset(pair)] for pair in scope), mask) for scope, mask in tables]

    return ConnectedParityBlocks(raw, internal(local_tables), internal(connector_tables))
