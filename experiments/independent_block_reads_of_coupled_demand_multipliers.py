"""Randomly rescale a planted two-prime cover with K coefficient masks.

Input is the same two sections as the punctured transport, plus a complete
coefficient count K. The extra partial coefficient of each print stays unused.
"""

from dataclasses import dataclass

from coupled_demand_multipliers_with_correct_prime_laws import Coupling, quotient


def values(layer, coefficients):
    """Evaluate a base-power-basis polynomial in the same order as the issuer."""
    if not 1 <= len(coefficients) <= layer.degree_bound:
        raise ValueError("missing coefficient")
    result = []
    for i in range(layer.blocks):
        t = layer.vector(0)
        for c in reversed(coefficients):
            z = layer.mul(t, layer.vector(i))
            t = tuple((x + y) % layer.q for x, y in zip(c, z, strict=True))
        result.append(t)
    return tuple(result)


@dataclass(frozen=True)
class Result:
    lists: tuple
    # Empty for the independent tail or an identically zero mask.
    # Keep partial attempts so every frame is counted.
    words: tuple = ()
    roots: tuple = ()

    @property
    def planted(self):
        return bool(self.words) and not any(self.roots)


class Masked(Coupling):
    def __init__(self, d, three, five, K):
        super().__init__(d, three, five)
        if not d <= K <= min(t.upper.degree_bound for t in self.arms):
            raise ValueError("complete degree budget violated")
        self.K = K
        self.orders = tuple(t.upper.q**t.upper.size for t in self.arms)
        self.cycle = self.size * (self.radix * self.orders[0] * self.orders[1]) ** K

    def sample(self, index):
        if not 0 <= index < self.cycle:
            raise ValueError("outside full cycle")
        n, ind = divmod(index, self.size)
        n, fresh = divmod(n, self.radix**self.K)
        coefficients = []
        for order, t in zip(self.orders, self.arms, strict=True):
            row = []
            for _ in range(self.K):
                n, x = divmod(n, order)
                row.append(t.upper.vector(x))
            coefficients.append(tuple(row))
        assert not n
        if any(not any(map(any, row)) for row in coefficients):
            # The conditional complete-pair law here is the independent law.
            return Result(self.independent(ind))
        rescue = []
        for _ in range(self.K):
            fresh, r = divmod(fresh, self.radix)
            rescue.append(self.pair(r, False))
        pairs = []
        for i in range(self.D):
            ind, r = divmod(ind, self.radix)
            pairs.append(tuple(t.z for t in self.arms) if i < self.d else self.pair(r, True))
        lists = []
        words = []
        roots = []
        for j, t in enumerate(self.arms):
            f = values(t.upper, coefficients[j])
            nr = 0
            mult = []
            word = []
            for i, v in enumerate(f):
                if any(v):
                    a = quotient(t.upper, pairs[i][j], v)
                else:
                    a = rescue[nr][j]
                    nr += 1
                mult.append(a)
                word.extend(t.word(t.upper.mul(a, v)))
            assert nr < self.K
            lists.append(tuple(mult))
            words.append(tuple(word))
            roots.append(nr)
        if not any(roots):
            assert all(all(w[: len(t.y) * self.d]) for w, t in zip(words, self.arms, strict=True))
            assert all(x or y for x, y in zip(*words, strict=True))
        return Result(tuple(lists), tuple(words), tuple(roots))

    def bounded(self, tape, bits):
        """Use the unchanged independent enumeration on the last short cycle."""
        if bits < 0 or not 0 <= tape < 2**bits:
            raise ValueError("outside the fair clock")
        cycle, index = divmod(tape, self.cycle)
        if cycle == 2**bits // self.cycle:
            return self.independent(tape % self.size)
        return self.sample(index).lists


def small():
    from coupled_demand_multipliers_with_correct_prime_laws import Arm
    from linear_support_by_two_recovered_evaluation_spaces import Layer, units

    def arm(q):
        return Arm(Layer(q, 3, units(7)[:2], 2), (0, 0, 1, 1, 1, 1, 1), (1, 1))

    law = Masked(1, arm(3), arm(5), 2)
    assert law.cycle % law.size == 0
    # A longer clock here than the asymptotic construction because
    # the local layer has dimension two at just three evaluation points.
    bits = (law.cycle - 1).bit_length() + 3
    stop = (2**bits // law.cycle) * law.cycle
    assert law.bounded(stop, bits) == law.independent(stop % law.size)
    a, b = law.orders
    prefix = law.size * law.radix**2
    # Both constant polynomials one, then X in the first, then zero there.
    planted = law.sample((1 + a * a) * prefix)
    rescue = law.sample((a + a * a) * prefix + 5 * law.size)
    ordinary = law.sample(a * a * prefix)
    assert planted.planted and rescue.roots == (1, 0) and not rescue.planted
    assert rescue.lists[0][0] == law.pair(5, False)[0]
    assert not ordinary.words and ordinary.lists == law.independent(0)
    assert law.bounded((1 + a * a) * prefix, bits) == planted.lists
    print("cycle", law.cycle, "independent", law.size, "orders", a, b, "roots", rescue.roots)


if __name__ == "__main__":
    small()
