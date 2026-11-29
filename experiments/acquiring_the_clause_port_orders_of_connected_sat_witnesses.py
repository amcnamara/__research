"""Finite optimal read probabilities on the rotated, connected ternary prism layouts."""

from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import comb, isqrt

from interference_under_a_left_syndrome_budget import choose, krawtchouk


def classical_exact(cells,reads,linear=False):
    m = 6*cells
    if cells < 1 or reads not in range(m+1):
        raise ValueError("invalid number of cells or scalar reads")
    left = m-reads
    if left == 0:
        return Fraction(1)
    if linear:
        return Fraction((1<<min(cells,left))+1,3**left)
    ways = (1<<cells)+1 if reads == 0 else 1<<(left//6)
    return Fraction(ways,3**left)


@lru_cache(None)
def ball_kernel(m,budget,distance):
    """Unnormalized ternary Fourier ball at a word with the specified weight."""
    if distance==0:
        return sum(comb(m,j)*2**j for j in range(budget+1))
    # Cumulative coefficients remove one factor of (1-z).
    return sum((-1)**j*comb(distance-1,j)*choose(m-distance,budget-j)*2**(budget-j)
               for j in range(min(distance-1,budget)+1))


def quantum_interval(cells,budget,bits=80):
    """Enclose the exact optimum by rounding its sole square root upwards and downwards."""
    m = 6*cells
    if cells < 1 or budget not in range(m+1) or bits < 0:
        raise ValueError("invalid coherent budget or enclosure precision")
    kernels = [ball_kernel(m,budget,6*d) for d in range(cells+1)]
    spectrum = [sum(krawtchouk(cells,d,j)*value for d,value in enumerate(kernels))
                for j in range(cells+1)]
    a,b = spectrum[0],kernels[0]
    delta = (a-b)**2+4*(1<<cells)*kernels[cells]**2
    # Enclose the only irrational term before dividing by the common integer denominator.
    scale = 1<<bits
    radicand = delta*scale**2
    root = isqrt(radicand)
    denominator = 2*3**m*scale
    other = 2*scale*max(spectrum[1:])
    lower = max(other,scale*(a+b)+root)
    upper = max(other,scale*(a+b)+root+int(root*root != radicand))
    return Fraction(lower,denominator),Fraction(upper,denominator)


def cell_distribution(tag):
    """Distribution counts of six independent trits with their sum pinned to tag, before normalization."""
    coefficient = 2 if tag==0 else -1
    return tuple(comb(6,j)*(2**j+coefficient*(-1)**j)//3 for j in range(7))


def multiply_counts(a,b):
    out = [0]*(len(a)+len(b)-1)
    for j,x in enumerate(a):
        for k,y in enumerate(b):
            out[j+k] += x*y
    return out


def conditional_weight_counts(cells,zeros):
    poly = [1]
    for i in range(cells):
        poly = multiply_counts(poly,cell_distribution(int(i>=zeros)))
    return poly


def blind_edit_volume(cells):
    """Counts by minimum ternary distance to the verified cube or the exceptional word."""
    block = Counter()
    for a in range(7):
        for b in range(7-a):
            block[(6-max(a,b),a+b)] += comb(6,a)*comb(6-a,b)
    counts = {(0,0):1}
    for _ in range(cells):
        nxt = Counter()
        for (u,v),n in counts.items():
            for (c,d),w in block.items():
                nxt[u+c,v+d] += n*w
        counts = nxt
    out = [0]*(6*cells+1)
    for (a,b),n in counts.items():
        out[min(a,b)] += n
    return out


@lru_cache(None)
def covering_boxes(width):
    """Cover all trit words by translates w-{0,1}^width, using maximum new coverage."""
    words = tuple(product(range(3),repeat=width))
    indices = {word:i for i,word in enumerate(words)}
    binary = tuple(product((0,1),repeat=width))
    boxes = []
    for center in words:
        boxes.append(sum(1<<indices[tuple((c-b)%3 for c,b in zip(center,delta))] for delta in binary))
    uncovered = (1<<len(words))-1
    centers = []
    while uncovered:
        best = max(range(len(boxes)),key=lambda i:(boxes[i]&uncovered).bit_count())
        centers.append(words[best])
        uncovered &= ~boxes[best]
    return tuple(centers)


def encode_layout(layout,width):
    """Return five trits per cell and one covering-box address per group of cells."""
    if len(layout)%6 or width<1 or any(a not in range(3) for a in layout):
        raise ValueError("expected six normalized trits per cell and positive group width")
    residues = []
    leading = layout[::6]
    for j,t in enumerate(leading):
        residues.extend((a-t)%3 for a in layout[6*j+1:6*j+6])
    addresses = []
    for start in range(0,len(leading),width):
        group = leading[start:start+width]
        centers = covering_boxes(len(group))
        index = next(i for i,w in enumerate(centers) if all((c-t)%3<2 for c,t in zip(w,group)))
        addresses.append(index)
    return tuple(residues),tuple(addresses)


def decode_layout(message,cells,width):
    residues,addresses = message
    out = []
    for j,index in enumerate(addresses):
        centers = covering_boxes(min(width,cells-j*width))
        for k,u in enumerate(centers[index]):
            i = j*width+k
            out.extend((u+v)%3 for v in (0,*residues[5*i:5*i+5]))
    return tuple(out)
