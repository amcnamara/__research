"""Check a high-entropy candidate using full-matrix local votes or the registered mean."""

from fractions import Fraction

from auditing_normalized_site_updates_on_signed_sat_rows import RetainedSiteUpdates
from canceling_unobserved_star_components_in_activity_polynomials import fundamental
from synthesizing_pauli_clause_updates import parity


class IncidentThermalAudit:
    def __init__(self, records, names):
        self.updates = RetainedSiteUpdates(records,names)
        self.active = [i for i,entries in enumerate(self.updates.incident) if entries]

    def independent_stars(self):
        rows = [mask for mask,_ in self.updates.records]
        return all(not fundamental([rows[i] for i in self.updates.incident[j]])[1]
                   for j in self.active)

    def observations(self, word, rng, weight=Fraction(1,256)):
        site = rng.choice(self.active)
        addresses = self.updates.incident[site]
        downhill = self.updates.loss_change(word,site) < 0
        first = self.updates.miss(word,rng.choice(addresses))
        second = self.updates.miss(word,rng.choice(addresses))
        return int(downhill),pair_score(first,second,weight)


def pair_score(first, second, weight):
    weight = Fraction(weight)
    if not 0 < weight <= 1 or first not in (0,1) or second not in (0,1):
        raise ValueError("two binary failures and a positive Gibbs weight are required")
    gamma = (1-weight)/(1+weight)
    lo,hi = min(-gamma,gamma-1),gamma+1
    a,b = 1-2*first,1-2*second
    return (gamma*a*b-Fraction(a+b,2)-lo)/(hi-lo)


def certified_bulk_upper(rows, sign):
    """Rational upper bound for the true normalized log partition at weight 1/256."""
    if not rows or any(mask <= 0 for mask in rows) or sign < 0 or sign.bit_length() > len(rows):
        raise ValueError("a nonempty signed matrix with nonzero binary masks is required")
    basis,cycles = fundamental(rows)
    u = Fraction(255,257)
    penalty = sum((1-(-1)**parity(sign&z)*u**(z.bit_count()-1))/2 for z in cycles)
    return (Fraction(len(basis),8)+penalty)/len(rows)
