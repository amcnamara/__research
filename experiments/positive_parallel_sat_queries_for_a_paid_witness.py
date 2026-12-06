"""Positive projections into proper SAT and their shared-inversion witness readout."""

from math import comb

from circuit_degrees_on_a_linear_sketch_syndrome import Circuit
from named_clique_witnesses_on_ordinary_edge_permissions import paid_bucket_readout, sorted_thresholds
from pinned_gate_sign_cnf import PinnedGateCNF
from sat_witness_inversions_on_permissions_and_binary_addresses import clause_catalogue, rank_of
from three_named_cells_in_a_proper_sat_permission_grid import permission_index


class BucketQuery:
    """One SAT answer about one affine bucket. Kind -1 asks for two distinct old words."""

    def __init__(self, n, equations, kind):
        if n < 3 or not -1 <= kind <= n:
            raise ValueError("expected proper SAT and an existence, pair or named-bit query")
        self.n = n
        self.equations = tuple(equations)
        self.kind = kind
        copies = 2 if kind == -1 else 1
        program = PinnedGateCNF(copies*n, 0, pin_inputs=False)
        pads = (program.pad, program.second, program.second+1)
        self.copied = []
        for copy in range(copies):
            offset = copy*n
            for source,row in enumerate(clause_catalogue(n)):
                translated = tuple(v+offset if v > 0 else v-offset for v in row)
                self.copied.append((source, translated))
            for mask, rhs in self.equations:
                if not 0 <= mask < 1 << n or rhs not in (0,1):
                    raise ValueError("invalid affine equation")
                terms = [i+offset+1 for i in range(n) if mask >> i & 1]
                parity = program.parity(terms)
                if parity == program.pad:
                    if rhs:
                        program.rows.append(pads)
                else:
                    program.rows.append((parity if rhs else -parity, *pads[:2]))
        if kind == -1:
            different = [program.xor(i, i+n) for i in range(1,n+1)]
            # An OR of all original-coordinate differences, split into proper triples.
            for i in range(n-3):
                helper = len(program.values)
                program.values.append(0)
                if i == 0:
                    program.rows.append((different[0], different[1], helper))
                else:
                    program.rows.append((-(helper-1), different[i+1], helper))
            if n == 3:
                program.rows.append(tuple(different))
            else:
                program.rows.append((-(len(program.values)-1), different[-2], different[-1]))
        elif kind > 0:
            program.rows.append((kind, *pads[:2]))
        self.names = len(program.values)-1
        self.width = 8*comb(self.names,3)
        self.fixed = tuple(dict.fromkeys(program.rows))
        self.fixed_indices = {permission_index(self.names,row) for row in self.fixed}
        self.projections = tuple((source, permission_index(self.names,row))
                                 for source,row in self.copied)
        if any(target in self.fixed_indices for _,target in self.projections):
            raise ValueError("an original permission was overwritten by a fixed constraint")

    def permissions(self, source_mask):
        """Every unmentioned raw coordinate is one, and every variable wire is a positive copy."""
        if not 0 <= source_mask < 1 << (8*comb(self.n,3)):
            raise ValueError("source word exceeds the public permission alphabet")
        raw = bytearray([1])*self.width
        for target in self.fixed_indices:
            raw[target] = 0
        for old,target in self.projections:
            raw[target] = source_mask >> old & 1
        return raw


def random_permutation(n, rng):
    """A uniformly random invertible binary linear part and an independent affine shift."""
    while True:
        rows = tuple(rng.randrange(1 << n) for _ in range(n))
        if rank_of(rows) == n:
            return tuple((row,rng.randrange(2)) for row in rows)


class ParallelSATWitness:
    """Compile all queries before reading any decision answer or the actual fair input."""

    def __init__(self, n, pilots, tapes):
        if not pilots or not tapes or not tapes[0]:
            raise ValueError("empty pilot or sampling library")
        self.n = n
        self.tape_bits = (len(tapes)-1).bit_length()
        trials = len(tapes[0])
        if len(tapes) != 1 << self.tape_bits or any(len(tape) != trials for tape in tapes):
            raise ValueError("use a power-of-two tape library with equal trial counts")
        maps = [*pilots, *(h for tape in tapes for h in tape)]
        if any(len(h) != n or rank_of(a for a,_ in h) != n or
               any(not 0 <= a < 1 << n or b not in (0,1) for a,b in h) for h in maps):
            raise ValueError("a trial must specify an affine permutation")
        self.queries = []
        indices = {}

        def query(equations, kind):
            key = (tuple(sorted(equations)), kind)
            if key not in indices:
                indices[key] = len(self.queries)
                self.queries.append(BucketQuery(n, *key))
            return indices[key]

        pilot_wires = [[query(h[:j], 0) for h in pilots] for j in range(1,n+1)]
        reader_wires = {}
        for seed,tape in enumerate(tapes):
            for level in range(n+1):
                depth = min(n, level+1)
                groups = []
                for h in tape:
                    prefix = h[:depth]
                    one, two = query(prefix,0), query(prefix,-1)
                    bit_answers = [query(prefix,i) for i in range(1,n+1)]
                    groups.append((one,two,[one, *bit_answers]))
                reader_wires[seed,level] = ([v for one,two,_ in groups for v in (one,two)],
                                            [values for _,_,values in groups])
        q = len(self.queries)
        self.circuit = Circuit(q+self.tape_bits)
        needed = (7*len(pilots)+23)//24
        scale = [self.circuit.gate(1,())]
        for wires in pilot_wires:
            scale.append(sorted_thresholds(self.circuit,wires)[needed])
        self.levels = scale
        self.outputs = paid_bucket_readout(
            self.circuit, scale, range(q,q+self.tape_bits), trials, n+1,
            lambda seed,level: reader_wires[seed,level])
