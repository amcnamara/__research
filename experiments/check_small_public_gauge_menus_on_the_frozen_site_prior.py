"""Check a small public translation menu against one genuinely frozen four-cell site law."""

from fractions import Fraction as F
from math import log, sqrt

from check_correct_syndrome_thermal_weights import altered_cell_multiplicities
from cubic_fourier_accuracy import walsh


def compensated_menu():
    table, _, _, original = altered_cell_multiplicities()
    size, count = 8**4, 4
    digits = [tuple((x>>(3*i)) & 7 for i in range(count)) for x in range(size)]
    old = [original.get(v,0) for v in digits]
    scores = [sum(sum(table[v]) for v in y) for y in digits]
    menu = (0,1,2,3)
    removed = {x for x in range(size) if any(old[x^g] == 0 for g in menu)}
    slopes = [sum(((v&s).bit_count()%2)<<(v-1) for v in (1,2,3)) for s in range(4)]
    subgroup = [sum(v<<(3*i) for i in range(count)) for v in slopes]
    assert len(removed) < size//2
    assert all(x^s in removed for x in removed for s in subgroup)
    doubled = set()
    for x in range(size):
        if len(doubled) == len(removed):
            break
        if x not in removed and x not in doubled:
            doubled.update(x^s for s in subgroup)
    density = [0 if x in removed else 1+int(x in doubled) for x in range(size)]
    assert sum(density) == size and set(density) == {0,1,2}
    for cell in range(count):
        for i in range(6):
            assert sum(a*table[y[cell]][i] for a,y in zip(density,digits,strict=True)) == size//2
    floor = [min(scores[x^g] for x in range(size) if density[x]) for g in menu]
    assert min(floor) > 6
    m = 24
    cold = [256**(m-v) for v in scores]
    base = sum(cold)
    product = [a*b for a,b in zip(walsh(density),walsh(cold),strict=True)]
    masses = [v//size for v in walsh(product)]
    assert all(masses[g] == sum(density[x]*cold[x^g] for x in range(size)) for g in menu)
    true = 1+(log(size)-log(base))/(m*log(256))
    endpoints = [1+(log(size)-log(v))/(m*log(256)) for v in masses]
    assert true < .063 and all(endpoints[g] > .25 for g in menu)
    uniform = sum(endpoints)/size
    # Restrict a uniform gauge by up to nine independent fixed coordinate equations.
    for fixed in (0,2,5,9):
        allowed = endpoints[::1<<fixed]
        assert abs(sum(allowed)/len(allowed)-uniform) <= sqrt(12*9/(2*m*m)*fixed*log(2))+1e-12
    assert F(1,61440)-F(7,10*100000)-F(1,500000) > F(1,200000)
    return len(removed), len(doubled), floor, true, [endpoints[g] for g in menu], uniform


if __name__ == "__main__":
    print("Frozen deleted/doubled states, minimum translated losses, true/menu/uniform risk",
          compensated_menu())
