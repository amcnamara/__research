"""Paired orientations in the coherent named-incidence model for guarded SAT covers."""

from fractions import Fraction
from math import comb

from local_terms_on_guarded_matching_covers import cover_offsets
from named_incidence_queries_on_guarded_covers import Incidences


def flat_paired_cover(sheets, repeats=2):
    """The connected planting whose pair-constant assignments all lose exactly one eighth."""
    if sheets < 2 or sheets % 2 or repeats < 2:
        raise ValueError("use an even fiber and at least two complete corner sets")
    half = sheets//2
    return [[[2*((t//2+int(j//8==1 and i==2)) % half)+((t&1)^d)
              for t in range(sheets)] for i,d in enumerate(cover_offsets(j,True))]
            for j in range(8*repeats)]


def swap_old_word(word, orientations, pairs):
    even_sites = sum(1<<(2*i) for i in range(pairs) if orientations>>i&1)
    return word ^ (3*(even_sites & (word ^ (word>>1))))


def switch_span(pairs, queries):
    return sum(comb(pairs,i) for i in range(min(pairs,queries)+1))


class PairedDictionary:
    """All input dependence beyond the supplied tables is in one bit per named variable pair."""

    def __init__(self, baseline, variable_names=None, row_names=None):
        self.base = Incidences(baseline)
        self.sheets = s = self.base.sheets
        self.types = self.base.types
        if s % 2:
            raise ValueError("paired labels need an even sheet count")
        self.pairs = 3*s//2
        identity = tuple(range(s))
        self.variables = tuple(map(tuple,variable_names)) if variable_names is not None else (identity,)*3
        self.rows = tuple(map(tuple,row_names)) if row_names is not None else (identity,)*self.types
        if len(self.variables)!=3 or len(self.rows)!=self.types or any(
                sorted(p)!=list(identity) for p in self.variables+self.rows):
            raise ValueError("each fiber needs a permutation of its public names")
        def inverse(p):
            result = [None]*s
            for i,x in enumerate(p):
                result[x] = i
            return result
        self.var_inverse = tuple(map(inverse,self.variables))
        self.row_inverse = tuple(map(inverse,self.rows))

    def replies(self, j, i, x, inverse=False):
        """Return the controlling bit and the two actual responses to this one address."""
        if inverse:
            v = self.var_inverse[i][x]
            answers = [self.rows[j][self.base.read(j,i,v ^ b,True)] for b in (0,1)]
        else:
            v = self.base.read(j,i,self.row_inverse[j][x])
            answers = [self.variables[i][v ^ b] for b in (0,1)]
        return i*(self.sheets//2)+v//2,*answers

    def phase_address(self, k):
        """Use a single XOR-response query to phase-kick the named orientation."""
        i,pair = divmod(k,self.sheets//2)
        t = self.rows[0][self.base.read(0,i,2*pair,True)]
        bit,a,b = self.replies(0,i,t)
        if bit != k or a == b:
            raise ArithmeticError("invalid pair-address translation")
        different = a ^ b
        character = different & -different
        return (0,i,t),character,int(bool(a&character))

    def actual_cover(self, orientations):
        cover = []
        for j in range(self.types):
            row = []
            for i in range(3):
                mapping = [None]*self.sheets
                for t in range(self.sheets):
                    v = self.base.read(j,i,t)
                    k = i*(self.sheets//2)+v//2
                    mapping[self.rows[j][t]] = self.variables[i][v ^ ((orientations>>k)&1)]
                row.append(mapping)
            cover.append(row)
        return cover

    def named_word(self, baseline_word):
        return sum(((baseline_word>>(i*self.sheets+t))&1) << (i*self.sheets+v)
                   for i,p in enumerate(self.variables) for t,v in enumerate(p))


def measured_offsets(dictionary, orientations, coefficients):
    """Exact Fourier measurement law after phase-kicking a supplied sparse integer amplitude."""
    group = 1 << dictionary.pairs
    if not coefficients or any(not 0 <= k < group for k in coefficients):
        raise ValueError("invalid Fourier support")
    normalizer = group*sum(c*c for c in coefficients.values())
    if not normalizer:
        raise ValueError("nonzero coefficient vector required")
    phased = {}
    for subset,c in coefficients.items():
        for k in range(dictionary.pairs):
            if subset>>k&1:
                address,character,constant = dictionary.phase_address(k)
                bit,a,b = dictionary.replies(*address)
                response = b if orientations>>bit&1 else a
                if ((response&character).bit_count() ^ constant)&1:
                    c = -c
        phased[subset] = c
    return tuple(Fraction(sum(c*(1-2*((subset&y).bit_count()%2)) for subset,c in phased.items())**2,
                          normalizer) for y in range(group))


def flat_partial_word(dictionary, parities):
    """Use one measured A/B parity per solved pair and constant zero elsewhere."""
    half = dictionary.sheets//2
    if len(parities) > half or any(p not in (0,1) for p in parities):
        raise ValueError("one measured binary parity per solved cell")
    w = 0
    for k,parity in enumerate(parities):
        w |= 1<<(2*k+1)
        w |= 1<<(dictionary.sheets+2*k+(1^parity))
    return dictionary.named_word(w)


def coherent_pair_parity(dictionary, orientations, k):
    """Simulate the two-address interference measurement yielding the A/B parity exactly."""
    half = dictionary.sheets//2
    signs = []
    for bit in (k,half+k):
        address,character,correction = dictionary.phase_address(bit)
        _,a,b = dictionary.replies(*address)
        answer = b if orientations>>bit&1 else a
        signs.append(1-2*(((answer&character).bit_count() ^ correction)&1))
    # The plus/minus outcomes have squared amplitudes (signs[0] +/- signs[1])^2/4.
    return int(signs[0] != signs[1])


def fixed_word_pass_table(scores, pairs, clauses):
    """Acceptance as a set of hidden group elements for every literal fixed output."""
    group = 1 << pairs
    if len(scores) != 1 << (2*pairs):
        raise ValueError("need all Boolean old-word scores")
    expanded = [sum(1<<(2*i) for i in range(pairs) if g>>i&1) for g in range(group)]
    output = []
    for w in range(len(scores)):
        unequal = w ^ (w>>1)
        output.append(sum(1<<g for g,mask in enumerate(expanded) if
                          32*scores[w^(3*(mask&unequal))] < 3*clauses))
    return output


def pass_kernel(acceptance, pairs, support):
    """Unnormalized Walsh Gram matrix for a supplied report orbit and query support."""
    group = 1 << pairs
    coefficients = {key:sum(1-2*((key&g).bit_count()%2) for g in range(group) if acceptance>>g&1)
                    for key in {a^b for a in support for b in support}}
    return [[coefficients[a^b] for b in support] for a in support]


def public_gate_word(binary_word, variables):
    """The fresh binary gate copy of old variable v has zero-based printed position 3v."""
    return sum(((binary_word>>(3*v))&1)<<v for v in range(variables))
