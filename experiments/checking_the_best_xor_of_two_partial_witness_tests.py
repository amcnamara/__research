"""Ordinary decoded discrepancy on the two restricted-clause views."""
from itertools import product
from fractions import Fraction as F
from controlled_sweeps_across_mounted_copy_cycles import source, words


def both(k):
    m, L = 3*k//2, 1 << k
    def local(mode, share):
        indices = list(range(k))+list(range(share*k, (share+1)*k))
        relabel = {v+1: i for i, v in enumerate(indices)}
        rows = [tuple((relabel[v], b) for v, b in row) for row in source(m, mode)
                if all(v in relabel for v, b in row)]
        out = {}
        for x in words(2*k):
            if all(any(x[v] == b for v, b in row) for row in rows):
                assert x[:k] not in out
                out[x[:k]] = x[k:]
        return out
    assert not local("none", 1) and not local("none", 2)
    for mode, a in (("one", 1), ("both", 2)):
        left, right = local(mode, 1), local(mode, 2)
        assert len(left) == a and set(left) == set(right)
        best = 0
        for z in left:
            x = z+left[z]+right[z]
            assert all(any(x[v-1] == b for v, b in r) for r in source(m, mode))
            mx = 0
            for dl, dr in product((0, 1), repeat=2):
                changed = sum((dl and u == left[z]) ^ (dr and t == right[z])
                              for u, t in product(words(k), repeat=2))
                assert changed == (L-1)*(dl+dr)+(dl ^ dr)
                mx = max(mx, changed)
            assert mx == changed == 2*(L-1)
            best += mx
        assert F(best, L**3) == 2*a*(F(1, L**2)-F(1, L**3))
        print("variables", 3*k, mode, "roots", a, "best gap", F(best, L**3))


if __name__ == "__main__":
    both(2)
    both(6)
