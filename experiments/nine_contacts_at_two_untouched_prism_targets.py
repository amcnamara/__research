"""Frozen endpoint arithmetic. No assertion of realized suffixes or a sampler."""
from fractions import Fraction as F


def chance(u, separate):
    # Normalize by all signal weights with the two targets vacant.
    # Inactive masses 1, u^5, u^5. Active per-key masses u^9 times
    # (1,1,u) if one neighbor is left, (1,u,u) if two are left.
    w = (2 + separate) * u**9
    return 1 - (1 + w) / (1 + 2*u**5 + w*(1 + u + (u if separate else 1)))


if __name__ == "__main__":
    for separate in (False, True):
        a, b = (chance(1/(1+F(r,10**6)), separate) for r in (63817,733908))
        print(separate, float(a), float(b), float(a-b))
        assert a-b > F(5035,10000)
