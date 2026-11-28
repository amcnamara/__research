"""Read core signing parity from measured loss and a balanced private-leaf Hadamard outcome."""

from collections import Counter
from fractions import Fraction as F
from math import comb

from cubic_fourier_accuracy import walsh
from interference_under_a_left_syndrome_budget import krawtchouk


def private_leaf_mask(rows):
    """Choose one degree-one old variable in every public row with two private leaves."""
    rows = tuple(tuple(row) for row in rows)
    degree = Counter(v for row in rows for v in row)
    mask = 0
    for row in rows:
        private = [v for v in row if degree[v] == 1]
        if len(private) == 2:
            mask |= 1 << min(private)
    return mask


def core_parity_on_balance(loss, fourier_word, leaf_mask):
    """Use one public private-leaf bit per added row, with a positive even number of rows."""
    size = leaf_mask.bit_count()
    if leaf_mask <= 0 or size % 2:
        raise ValueError("the monitored leaf mask must have positive even size")
    if 2*(fourier_word & leaf_mask).bit_count() == size:
        return loss % 2
    return None


def balance_probability(size, eta=F(7, 8)):
    if size <= 0 or size % 2 or eta <= 0:
        raise ValueError("need a positive even size and a positive weight")
    eta = F(eta)
    half = size//2
    collision = sum(comb(half, j)**2*eta**(2*j) for j in range(half+1))/(1+eta)**size
    return F(comb(size, half), 1 << size)*collision


def full_record_law(image, signing, eta=F(7, 8)):
    """Exact law of (loss, all Fourier bits), computed from the row image at every old word."""
    eta = F(eta)
    losses = [(y ^ signing).bit_count() for y in image]
    histogram = Counter(losses)
    normalizer = len(image)*sum(count*eta**v for v, count in histogram.items())
    result = {}
    for v in histogram:
        amplitudes = walsh([int(w == v) for w in losses])
        factor = eta**v/normalizer
        result.update({(v, h): factor*a*a for h, a in enumerate(amplitudes) if a})
    return result


def leaf_weight_law(core_histogram, leaves, measured, eta=F(7, 8)):
    """Exact (total loss, measured-leaf Fourier weight) after tracing out the other old bits."""
    if not 0 <= measured <= leaves:
        raise ValueError("the measured leaf count exceeds the number of private rows")
    eta = F(eta)
    omitted = leaves-measured
    core_scale = sum(count*eta**w for w, count in core_histogram.items())
    outside = Counter()
    for w, count in core_histogram.items():
        for j in range(omitted+1):
            outside[w+j] += count*comb(omitted, j)*eta**(w+j)
    scale = core_scale*(1+eta)**leaves*(1 << measured)
    law = Counter()
    for ell in range(measured+1):
        for d in range(measured+1):
            coefficient = krawtchouk(measured, ell, d)
            if coefficient:
                factor = comb(measured, d)*coefficient**2*eta**ell/scale
                for w, weight in outside.items():
                    law[w+ell, d] += weight*factor
    return dict(law)
