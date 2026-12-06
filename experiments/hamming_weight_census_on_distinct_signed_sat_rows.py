"""Distinct ordinary SAT rows, saturated sign tables and symmetric chains of variable addresses."""

from itertools import combinations, product
from math import comb

from pinned_gate_sign_cnf import zero_pad_rows
from sat_witness_inversions_on_permissions_and_binary_addresses import as_mask, row_holds


def name_histogram(n):
    """Count 1-based names by weight from the binary prefix of n."""
    counts = [0]*(n.bit_length()+1)
    fixed_ones = 0
    for j in reversed(range(n.bit_length())):
        if n >> j & 1:
            for ones in range(j+1):
                counts[fixed_ones+ones] += comb(j,ones)
            fixed_ones += 1
    counts[fixed_ones] += 1
    counts[0] -= 1
    return counts


def row_weight_census(n):
    """Coefficient table of (1+z)^3 e_3(z^popcount(1),...,z^popcount(n))."""
    if n < 3:
        raise ValueError("proper triples require at least three variables")
    width = 3*(n.bit_length()+1)
    dp = [[0]*(width+1) for _ in range(4)]
    dp[0][0] = 1
    for d,count in enumerate(name_histogram(n)):
        for k in (3,2,1):
            for take in range(1,min(k,count)+1):
                shift = take*d
                ways = comb(count,take)
                for w in range(width+1-shift):
                    dp[k][w+shift] += dp[k-take][w]*ways
    census = [0]*(width+1)
    for w,count in enumerate(dp[3]):
        if count:
            for q, ways in enumerate((1,3,3,1)):
                census[w+q] += count*ways
    assert sum(census) == 8*comb(n,3)
    return census


def aggregate_interval(census, m):
    if not 0 <= m <= sum(census):
        raise ValueError("outside the distinct clause range")

    def extremum(weights):
        free, total = m, 0
        for w in weights:
            take = min(free,census[w])
            total += take*w
            free -= take
            if not free:
                break
        return total

    return extremum(range(len(census))), extremum(reversed(range(len(census))))


def symmetric_chains(height):
    chains = [(0,)]
    for bit in range(height):
        flag = 1 << bit
        following = []
        for chain in chains:
            following.append((*chain,chain[-1] | flag))
            if len(chain) > 1:
                following.append(tuple(x | flag for x in chain[:-1]))
        chains = following
    return chains


def central_band(height, delta):
    middle = height//2
    if delta < 1 or middle < 2*delta:
        raise ValueError("the central band needs two nonempty neutral margins")
    return middle-delta, middle+delta


def band_counts(height, delta):
    chains = comb(height,height//2-2*delta)
    return chains, delta*chains, (3*delta+1)*delta*chains


class DistinctMobileClauses:
    """A fixed row order. Every stage keeps all clause triples distinct up to literal order."""
    def __init__(self, n, height, delta, phases, filler_count, total_rows=None):
        if phases < 2 or filler_count < 2:
            raise ValueError("at least two phases and a pair of fillers are required")
        self.n, self.height = n, height
        self.low, self.high = central_band(height,delta)
        self.table = 1 << height
        self.phases = tuple(range(4,4+phases))
        fillers = tuple(range(4+phases,4+phases+filler_count))
        if n < 2*self.table-1 or fillers[-1] >= self.table or self.high-self.low+1 < phases:
            raise ValueError("names or band too small for the mobile table")
        self.pairs = list(combinations(fillers,2))
        self.fixed = list(zero_pad_rows((1,2,3)))
        self.fixed.extend((-a,-b,1) for a,b in combinations(self.phases,2))
        self.neutral = []
        for v in range(4,n+1):
            if v in self.phases:
                continue
            if self.table <= v < 2*self.table:
                phase = self.phase_at(v)
                if phase is None:
                    self.fixed.append((v,1,2))
                    self.neutral.append(v)
                else:
                    self.fixed.extend(((-v,phase,1),(v,-phase,1)))
            else:
                self.fixed.append((-v,1,2))
        walks = []
        for chain in symmetric_chains(height):
            start = chain[0].bit_count()
            if start > height//2-2*delta:
                continue
            for j in reversed(range(delta)):
                i = height//2-2*delta+j-start
                path = tuple(self.table+x for x in chain[i:i+3*delta+2])
                assert len(path) == 3*delta+2
                walks.append(path)
        assert len(walks) == band_counts(height,delta)[1]
        self.walks = walks
        self.mobile_count = len(walks)*len(self.pairs)
        if total_rows is not None:
            self.fill_to(total_rows)
        self.fixed = tuple(self.fixed)

    def phase_at(self, table_name):
        k = (table_name-self.table).bit_count()
        if self.low <= k <= self.high:
            return self.phases[(k-self.low) % len(self.phases)]
        return None

    def fill_to(self, total_rows):
        remaining = total_rows - len(self.fixed) - self.mobile_count
        if remaining < 0:
            raise ValueError("requested length smaller than the fixed construction")
        if not remaining:
            return
        already = {tuple(sorted(row)) for row in self.fixed}
        fixed_zero = [v for v in range(1,self.n+1)
                      if v not in self.phases and not self.table <= v < 2*self.table]
        for scope in combinations(fixed_zero,3):
            for signs in range(1,8):
                row = tuple(-v if signs >> i & 1 else v for i,v in enumerate(scope))
                if tuple(sorted(row)) not in already:
                    self.fixed.append(row)
                    remaining -= 1
                    if not remaining:
                        return
        raise ValueError("insufficient unused common clauses for the requested density")

    def initial(self):
        return [*self.fixed, *((a,b,path[0]) for a,b in self.pairs for path in self.walks)]

    def moves(self):
        slot = len(self.fixed)
        for a,b in self.pairs:
            for path in self.walks:
                for z in path[1:]:
                    yield slot, (a,b,z), self.phase_at(z)
                slot += 1

    def extension(self, phase):
        true = [*self.neutral]
        if phase is not None:
            true.append(phase)
            true.extend(v for v in range(self.table,2*self.table) if self.phase_at(v) == phase)
        return as_mask(i-1 for i in true)


def read_dense_word(n, rows, phases):
    """Try public table widths and bands, then check the complete assignment on the input."""
    phase_names = tuple(range(4,4+phases))
    for height in range(2,n.bit_length()):
        table = 1 << height
        if 2*table-1 > n or phase_names[-1] >= table:
            continue
        for delta in range(1,height//4+1):
            low, high = central_band(height,delta)
            for choice in (*phase_names,None):
                true = [] if choice is None else [choice]
                for v in range(table,2*table):
                    weight = (v-table).bit_count()
                    if (weight < low or weight > high or
                            phase_names[(weight-low) % phases] == choice):
                        true.append(v)
                word = as_mask(v-1 for v in true)
                if all(row_holds(row,word) for row in rows):
                    return word
    return None


def saturated_rows(n, word):
    rows = []
    for scope in combinations(range(1,n+1),3):
        for signs in product((1,-1),repeat=3):
            row = tuple(s*v for s,v in zip(signs,scope))
            if row_holds(row,word):
                rows.append(row)
    return rows


def saturation_word(rows,n):
    """Majorities on the received signed occurrences, followed by exact verification."""
    if len(rows) != 7*comb(n,3):
        raise ValueError("wrong row count for the saturation test")
    negatives = [0]*(n+1)
    for row in rows:
        for lit in row:
            if lit < 0:
                negatives[-lit] += 1
    b = comb(n-1,2)
    word = as_mask(i-1 for i in range(1,n+1) if negatives[i] == 3*b)
    return word if all(row_holds(row,word) for row in rows) else None


def flip_missing_sign(rows,word,site):
    """Move the absent corner on every incident triple, preserving all row positions."""
    if not word >> (site-1) & 1:
        raise ValueError("the positive sign-field direction takes a true site to false")
    smaller = word ^ (1 << (site-1))
    return [tuple(-v if abs(v) == site else v for v in row)
            if not row_holds(row,smaller) else row for row in rows]


def incident_threshold(n, v):
    """Largest uniform sensitivity from OR over an upper set or AND outside a lower set."""
    upper = sum(u != v and (u & v) == v for u in range(1,n+1))
    lower = sum(u != v and (u & v) == u for u in range(1,n+1))
    if upper <= lower:
        return "upper",7*(comb(n,3)-comb(n-upper,3)),comb(n-upper-1,2)
    return "lower",7*comb(n-lower-1,3),comb(n-lower-1,2)


def saturation_circuit(n, removed=0):
    """Read every named value on dense positive lists with fewer deletions than the calibrated gap."""
    from circuit_degrees_on_a_linear_sketch_syndrome import Circuit
    from fair_coin_circuits_for_named_matching_witnesses import invert_all
    from named_clique_witnesses_on_ordinary_edge_permissions import sorted_thresholds

    p = n.bit_length()
    rows = 7*comb(n,3)-removed
    if not 0 <= removed < min(incident_threshold(n,v)[2] for v in range(1,n+1)):
        raise ValueError("deletions exceed the per-row separation")
    circuit = Circuit(3*rows*(p+1))
    zeroes = []
    for v in range(1,n+1):
        kind,base,sensitive = incident_threshold(n,v)
        present = []
        for row in range(rows):
            literal_flags = []
            for i in range(3*row,3*row+3):
                offset = i*(p+1)
                required = circuit.fold(8,(offset+j for j in range(p) if v >> j & 1),1)
                outside = circuit.fold(14,(offset+j for j in range(p) if not v >> j & 1),0)
                sign = offset+p
                if kind == "upper":
                    hit = circuit.gate(8,(required,circuit.gate(14,(outside,sign))))
                else:
                    hit = circuit.gate(14,(outside,circuit.gate(8,(required,sign))))
                literal_flags.append(hit)
            present.append(circuit.fold(14,literal_flags,0) if kind == "upper"
                           else circuit.fold(8,literal_flags,1))
        zeroes.append(sorted_thresholds(circuit,present)[base+3*sensitive+1])
    return circuit, invert_all(circuit,zeroes)
