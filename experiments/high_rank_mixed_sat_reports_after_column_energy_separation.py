"""List high-rank SAT reports after identifying high-energy first columns from forward signs."""
from dataclasses import dataclass
from fractions import Fraction
from functools import cache
from math import ceil, isqrt, log

from affine_hulls_of_global_matching_scores import row_basis
from acquiring_merged_sat_words_from_damaged_quadratic_phases import MergedQuadraticReader
from forward_partners_for_high_rank_merged_sat_reports import ForwardPartnerReader
from quantum_source_fingerprint import character


@dataclass(frozen=True)
class EnergyMask:
    columns: frozenset
    certified: frozenset
    unseen_weight: Fraction
    exceptional_bound: int
    method: str

    @property
    def union_bound(self):
        return len(self.columns) + self.exceptional_bound - len(self.certified)


def separating_cube(width, column, removed):
    """Build at most max(1,2q) sites separating one character from the removed set."""
    differences = [column ^ v for v in removed]
    sites = [0]
    if 0 in differences:
        raise ValueError('an outside column is required')
    while differences:
        direction = 0
        for j in range(width):
            closing = [d for d in differences if d.bit_length() == j+1]
            positive = sum((d & direction).bit_count() % 2 for d in closing)
            if 2 * positive < len(closing):
                direction |= 1 << j
        sites += [v ^ direction for v in sites]
        differences = [d for d in differences if character(d,direction) == 1]
    return tuple(sites)


class PartialCharacterPartners(ForwardPartnerReader):
    """Each row is either supported by the known mask or is an injective exterior character."""

    def __init__(self, width, first, second, removed):
        super().__init__(width,first,second)
        self.removed = frozenset(removed)
        self.probe_cube = cache(lambda u: separating_cube(width,u,self.removed))
        self.signed_shape = cache(self._signed_shape)
        self.shifted_shape = cache(self._shifted_shape)

    def _first_row(self,y):
        u, phase = super()._first_row(y)
        if u in self.removed:
            return -1, 0
        probes = self.probe_cube(u)
        total = sum(character(x,u) * self.tables.sign(True,y,x) for x in probes)
        self.reads['separating-cube entries'] += len(probes)
        if not total:
            self.reads['omitted first rows'] += 1
            return -1, 0
        if total != phase * len(probes):
            raise ValueError('the input fails the exclusive-or-character row check')
        return u, phase

    def normalize(self, bits):
        constant = bits[0]
        slope = sum((bits[1 << i] ^ constant) << i for i in range(self.width))
        shape = bytes(bit ^ constant ^ ((slope & v).bit_count()%2) for v,bit in enumerate(bits))
        return constant, slope, shape

    def _signed_shape(self,u):
        n = 1 << self.width
        self.reads['fully read second rows'] += 1
        return self.normalize(bytes(self.tables.sign(False,u,v) < 0 for v in range(n)))

    def _shifted_shape(self,shape,t):
        self.reads['distinct translated row shapes'] += 1
        return self.normalize(bytes(shape[v ^ t] for v in range(len(shape))))

    def sample_row_character(self, y, first_shift, second_shift, threshold, failure, rng, inverse=None):
        u, phase = self.first_row(y)
        target = u ^ first_shift
        if not phase or target in self.removed:
            return 0
        n = 1 << self.width
        if n <= min(4096, 1 / threshold**2) and inverse is None:
            cu, lu, shape = self.signed_shape(u)
            cb, lb, other = self.signed_shape(target)
            ct, lt, translated = self.shifted_shape(other,second_shift)
            if shape == translated:
                self.reads['exact character products'] += 1
                partner = y ^ lu ^ lb ^ lt
                active, other_phase = self.first_row(partner)
                if active != target:
                    return 0
                sign = (1-2*(cu ^ cb ^ ct)) * character(lb,second_shift)
                return phase*other_phase*character(second_shift,partner)*sign
        return super().sample_row_character(y,first_shift,second_shift,threshold,failure,rng,inverse)


class EnergySeparatedReports:
    def __init__(self, width, first, second):
        self.width, self.first, self.second = width, first, second
        self.finder = MergedQuadraticReader(width,first,second,0)
        self.stages = []
        self.last_reader = None
        self.last_floor = None

    def calibrated_weights(self, columns, theta, failure, rng):
        if not columns:
            return {}
        n = 1 << self.width
        trials = ceil(128*log(2*len(columns)/failure)/theta**2)
        totals = dict.fromkeys(columns, 0)
        tables = self.finder.tables
        if n*n <= trials:
            for y in range(n):
                for u,g in tables.full_row(True,y).items():
                    if u in totals:
                        totals[u] += g*g
            return {u: Fraction(value,n) for u,value in totals.items()}
        for _ in range(trials):
            x, xp, y = (rng.getrandbits(self.width) for _ in range(3))
            response = tables.sign(True,y,x)*tables.sign(True,y,xp)
            for u in columns:
                totals[u] += response*character(u,x ^ xp)
        self.finder.reads['independent column-weight trials'] += trials
        return {u: Fraction(value,trials) for u,value in totals.items()}

    def acquire(self, q, incidence, rho, failure, rng, *, use_complete_first=True):
        if q < 0 or incidence < 1 or not 0 < rho <= 1 or not 0 < failure < 1:
            raise ValueError('invalid exceptional count, incidence, mass, or confidence')
        if not q:
            return EnergyMask(frozenset(),frozenset(),Fraction(),0,'empty')
        base_floor = Fraction(rho)/4
        cut = base_floor / (64*max(2,incidence)**2)
        pool_size = ceil(4/cut**2)
        final_theta = base_floor**2 / (4096*pool_size*q)
        rounds = ceil(1/final_theta).bit_length()+1
        local = Fraction(failure)/(2*rounds)
        certified = set()
        theta = Fraction(1,2)
        while True:
            columns = self.finder.marginal_columns(theta, local, rng)
            weights = self.calibrated_weights(columns, theta, local, rng)
            keep = {u for u,value in weights.items() if value >= theta/2}
            certified.update(u for u in keep if weights[u]-theta/8 > Fraction(incidence,1 << self.width))
            self.stages.append((theta,len(columns),len(keep),len(certified)))
            if len(certified) > q:
                raise ValueError('too many columns exceed the ordinary energy bound')
            if len(certified) == q:
                return EnergyMask(frozenset(certified),frozenset(certified),Fraction(),q,'energy saturation')
            tables = self.finder.tables
            n = 1 << self.width
            if (use_complete_first and theta <= Fraction(1,8)
                    and sum(first for first,_ in tables.cached) == n):
                counts = {}
                for y in range(n):
                    for u in tables.full_row(True,y):
                        counts[u] = counts.get(u,0) + 1
                exceptional = frozenset(u for u,count in counts.items() if count > incidence)
                if len(exceptional) > q:
                    raise ValueError('the complete first table exceeds the exceptional count')
                self.finder.reads['already paid first-row census'] += n
                return EnergyMask(exceptional,exceptional,Fraction(),len(exceptional),'complete first census')
            if theta <= final_theta:
                return EnergyMask(frozenset(keep|certified),frozenset(certified),(q-len(certified))*theta,
                                  q,'residual energy')
            theta /= 2

    def high_labels(self, mask, first_rows, second_rows, rho, incidence, rng, *,
                    exclusive_rows=False, first_offset=0, second_offset=0, failure=Fraction(1,32)):
        first_rows, second_rows = tuple(first_rows), tuple(second_rows)
        if not (0 <= first_offset < 1 << len(first_rows) and 0 <= second_offset < 1 << len(second_rows)):
            raise ValueError('invalid affine output offset')
        rho = Fraction(rho)
        rank = len(row_basis(first_rows))
        ratio = Fraction(mask.union_bound,1 << rank) / rho
        if 4*ratio > 1:
            return set()
        radicand = ceil(256**2 * ratio)
        upper = isqrt(radicand)
        upper += upper*upper < radicand
        floor = rho * (1-Fraction(upper,256))**2
        self.last_floor = floor
        reader = self.masked_reader(mask, incidence, floor, exclusive_rows)
        self.last_reader = reader
        rows = [(w,0) for w in first_rows] + [(0,t) for t in second_rows]
        labels = reader.joint_labels(rows,first_offset | (second_offset << len(first_rows)),floor,
                                     rng,failure=failure)
        low = (1 << len(first_rows))-1
        return {(z & low,z >> len(first_rows)) for z in labels}

    def masked_reader(self, mask, incidence, floor, exclusive_rows):
        if exclusive_rows:
            if mask.exceptional_bound != len(mask.certified) or incidence != 1:
                raise ValueError('the partial-permutation shortcut requires a saturated mask and incidence one')
            return PartialCharacterPartners(self.width,self.first,self.second,mask.columns)
        cut = floor / (64*max(2,incidence)**2)
        if 4096*ceil(4/cut**2)*mask.unseen_weight > floor**2:
            raise ValueError('the calibrated unseen weight is too large for the requested floor')
        reader = ForwardPartnerReader(self.width,self.first,self.second,incidence=max(2,incidence))
        reader.omitted = mask.columns
        return reader

    def conditional_labels(self, second_rows, second_offset, first_report, rho, incidence, q, rng, *,
                           quadratic_errors=None, exclusive_rows=False, failure=Fraction(1,32)):
        """Acquire the mask and coarse reports, and combine high and optional low ranks."""
        rho, failure = Fraction(rho), Fraction(failure)
        masks = tuple(second_rows)
        mask = self.acquire(q,incidence,rho,failure/4,rng)
        floor = rho/4
        probe = self.masked_reader(mask,incidence,floor,exclusive_rows)
        coarse = probe.joint_labels([(0,t) for t in masks],second_offset,floor,rng,failure=failure/4)
        self.coarse_reader = probe
        labels = set()
        for c in sorted(coarse):
            first_rows, offset = first_report(c)
            answers = self.high_labels(mask,first_rows,masks,rho,incidence,rng,exclusive_rows=exclusive_rows,
                                       first_offset=offset,second_offset=second_offset,
                                       failure=failure/(4*len(coarse)))
            labels.update((z,b) for z,b in answers if b == c)
        if quadratic_errors is not None:
            radius, density = quadratic_errors
            parent = MergedQuadraticReader(self.width,self.first,self.second,radius)
            cap = max(1,ceil(4*mask.union_bound/rho))
            labels.update(parent.merged_labels(masks,second_offset,first_report,rho,density,q,rng,
                                                ordinary_incidence=incidence,first_image_cap=cap,failure=failure/4))
            self.low_reader = parent
        return mask,labels
