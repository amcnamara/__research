"""Self-reduce three-dimensional matching using one estimated feature marginal per measured prism."""

from dataclasses import dataclass
from fractions import Fraction

from measuring_supported_affine_codes_on_planar_sat_ornaments import MeasuredMatching, compile_matching, physical_spin_check


@dataclass(frozen=True)
class CoverChoice:
    job: MeasuredMatching
    feature: int
    element: int
    first: frozenset
    second: frozenset

    def named_probe(self, case):
        """Return a single physical name and equivalent logical evidence with one measured lane."""
        sites, offset = physical_spin_check(case, self.job.features[self.feature], 0)
        endpoint_bundle = case.masks[0]
        first_site = (endpoint_bundle & -endpoint_bundle).bit_length() - 1
        name = abs(case.native.mapping[case.native.sites[first_site]])
        observations = list(self.job.physical(case))
        i = next(i for i, (scope, _) in enumerate(self.job.equations) if self.feature in scope)
        old, rhs = observations[i]
        if name in old or name in sites or not set(sites) <= set(old):
            raise ValueError("the old endpoint probe must be disjoint from the measured interiors")
        observations[i] = tuple(sorted((set(old) - set(sites)) | {name})), rhs ^ offset
        observations.append((tuple(sorted((*sites, name))), offset))
        return name, observations

    def oracle_arguments(self, case, pins, *, one_lane):
        """Give the sampler the signed print, pins, observations and requested signed bit only."""
        if one_lane:
            name, evidence = self.named_probe(case)
            return case.native.printed, pins, tuple(evidence), (name,), 0
        names, sign = physical_spin_check(case, self.job.features[self.feature], 0)
        return case.native.printed, pins, self.job.physical(case), names, sign


def next_choice(size, triples):
    """Return the two incident sublists and their already-measured prefix coordinate."""
    incidents = tuple(tuple(i for i, triple in enumerate(triples) if v in triple) for v in range(3 * size))
    if any(not row for row in incidents):
        return None
    split = next((v for v, row in enumerate(incidents) if len(row) > 1), None)
    if split is None:
        return None
    row = incidents[split]
    half = len(row) // 2
    job = compile_matching(size, triples)
    if half == 1:
        feature = row[0]
    else:
        previous = sum(max(0, len(links) - 2) for links in incidents[:split])
        feature = job.weighted + previous + half - 2
    return CoverChoice(job, feature, split, frozenset(row[:half]), frozenset(row[half:]))


def find_cover(size, triples, probability):
    """The callback estimates the chance that the indicated physical feature is one."""
    available = tuple(sorted(set(tuple(triple) for triple in triples)))
    if size < 1 or any(len(t) != 3 or any(not j * size <= v < (j + 1) * size for j, v in enumerate(t))
                       for t in available):
        raise ValueError("use one vertex from each of three equal consecutive shores")
    if len(available) < size:
        return None
    while (choice := next_choice(size, available)) is not None:
        remove = choice.second if probability(choice) >= Fraction(1, 2) else choice.first
        available = tuple(triple for i, triple in enumerate(available) if i not in remove)
    used = {v for triple in available for v in triple}
    if len(available) == size and len(used) == 3 * size:
        return available
    return None
