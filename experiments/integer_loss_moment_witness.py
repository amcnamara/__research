"""Three-moment separation and reconstruction on the consecutive integer loss values."""

from fractions import Fraction


def scaled_expectation(poly, moments):
    """512 E[p(V)] for coefficients in ascending order and raw moments of W=8V."""
    return sum(c * moments[i] * 8**(3-i) for i, c in enumerate(poly))


def integer_certificate(moments, e, L):
    """Return a separating polynomial, or None for a matching real law on L,...,e.

    The supplied moments are those of W=8V for a genuine integer loss 0 <= V <= e.
    A separating polynomial is nonnegative on every allowed loss and has negative mean.
    """
    if e < 0 or L < 0 or len(moments) != 4 or moments[0] != 1:
        raise ValueError("expected nonnegative integer loss bounds and four normalized moments")
    if L > e:
        return (-1,)
    if L == 0:
        return None
    mean_offset = 64*moments[1] - 512*L
    if mean_offset < 0:
        return (-L, 1)
    # For Q(j)=E[(V-L)(V-j)(V-j-1)], Q(j)-Q(j-1)=2 E[(V-L)(j-V)].
    first, last = L + 1, max(L + 1, e - 1)
    mixed = 8*moments[2] - 64*L*moments[1]
    if mean_offset:
        j = max(first, min(last, mixed // mean_offset))
    else:
        j = last if mixed >= 0 else first
    poly = (-L*j*(j+1), j*(j+1) + L*(2*j+1), -(L+2*j+1), 1)
    return poly if scaled_expectation(poly, moments) < 0 else None


def matching_loss_law(moments, e, L):
    """Return up to four rational atom masses on the allowed interval, or None."""
    if integer_certificate(moments, e, L) is not None:
        return None
    if e - L <= 3:
        nodes = tuple(range(L, e+1))
    else:
        # Interior atoms weighted by (V-L)(e-V) have mean K/H.
        H = scaled_expectation((-L*e, L+e, -1), moments)
        K = scaled_expectation((0, -L*e, L+e, -1), moments)
        if H:
            i = max(L+1, min(e-2, K // H))
            nodes = (L, i, i+1, e)
        else:
            nodes = (L, e)
    probabilities = {}
    for i in nodes:
        coeffs = [1]
        denom = 1
        for j in nodes:
            if i != j:
                coeffs = [a - j*b for a, b in zip([0, *coeffs], [*coeffs, 0])]
                denom *= i-j
        value = Fraction(scaled_expectation(coeffs, moments), 512*denom)
        if value:
            probabilities[i] = value
    return probabilities
