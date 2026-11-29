"""Compute the divided even output code of a signed matrix over Z/4."""

from collections import Counter, defaultdict

from grouped_tree_selection import insert, rank
from reading_a_named_boolean_word_from_four_residue_star_sums import SignedFourChecks
from recovering_signed_five_row_paths import recover_printed_junctions
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word
from synthesizing_pauli_clause_updates import binary_system, parity


class EvenOutputCode:
    """Signed one-based slots may repeat, including with opposite signs."""

    def __init__(self, slots, variables):
        self.slots = [tuple(row) for row in slots]
        self.variables = variables
        self.binary = []
        for row in self.slots:
            scope = 0
            for lit in row:
                if not 1 <= abs(lit) <= variables:
                    raise ValueError("signed slot outside the site set")
                scope ^= 1 << (abs(lit)-1)
            self.binary.append(scope)
        _,self.kernel = binary_system([(b,0) for b in self.binary],variables)
        self.rows = self.binary.copy()
        for j,pattern in enumerate(self.kernel):
            values = [(pattern >> k) & 1 for k in range(variables)]
            for i,residue in enumerate(self.sums(values)):
                if residue % 2:
                    raise ArithmeticError("a binary kernel basis vector produced an odd output")
                self.rows[i] |= (residue//2) << (variables+j)
        self.dimension = rank(self.rows)

    def sums(self, colors):
        if len(colors) != self.variables:
            raise ValueError("one color per signed column is required")
        return [sum((1 if lit>0 else -1)*colors[abs(lit)-1] for lit in row)%4
                for row in self.slots]

    def colors(self, coefficients):
        values = [2*((coefficients>>k)&1) for k in range(self.variables)]
        for j,pattern in enumerate(self.kernel):
            if coefficients & (1 << (self.variables+j)):
                # Ordinary addition of the lifts includes their binary carries.
                for k in range(self.variables):
                    values[k] += (pattern>>k)&1
        return [v%4 for v in values]

    def modal_subsystem(self):
        """Retain all most frequent signed patterns over each binary scope."""
        counts = defaultdict(Counter)
        for scope,row in zip(self.binary,self.rows):
            counts[scope][row] += 1
        kept = []
        for variants in counts.values():
            largest = max(variants.values())
            kept.extend(row for row,n in variants.items() if n == largest)
        coefficients,_ = binary_system([(row,1) for row in kept],self.variables+len(self.kernel))
        if coefficients is None:
            return None
        values = self.colors(coefficients)
        residues = self.sums(values)
        if any(s != 2*parity(row&coefficients) for s,row in zip(residues,self.rows)):
            raise ArithmeticError("the divided code disagrees with its quaternary realization")
        return values,residues.count(2)

    def extend_target_basis(self, colors):
        """Choose independent target-one equations preserving every prior success."""
        residues = self.sums(colors)
        if any(v%2 for v in residues):
            raise ValueError("the proposed output needs to be even in every row")
        pivots = {}
        selected = []
        for wanted in (2,0):
            for i,row in enumerate(self.rows):
                if residues[i]==wanted and insert(pivots,row):
                    selected.append(i)
        word,_ = binary_system([(self.rows[i],1) for i in selected],
                               self.variables+len(self.kernel))
        if word is None or len(selected)!=self.dimension:
            raise ArithmeticError("independent signed targets did not yield a full basis")
        return selected,self.colors(word)


def modal_native_word(printed):
    rows,kind,mapping = recover_printed_junctions(printed)
    checks = SignedFourChecks(rows)
    address = {v:i+1 for i,v in enumerate(checks.sites)}
    slots = [[(1 if v>0 else -1)*address[abs(v)] for v in checks.slots[p]] for p in checks.pivots]
    code = EvenOutputCode(slots,len(address))
    result = code.modal_subsystem()
    if result is None:
        return None
    colors,agreement = result
    cost,word = checks.round_word(dict(zip(checks.sites,colors,strict=True)))
    return _physical_word(printed,rows,kind,mapping,word,cost),cost,agreement,code.dimension
