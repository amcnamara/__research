"""One signed public clause body, with the history chosen after preprocessing."""
from math import cosh, log, sinh

from naming_a_multiparty_dnf_term_in_public_clause_activations import (
    Certificate, choose, decode, verify,
)


class Late(Certificate):
    """Each history addresses its own pair of owner tables by the original names."""

    def __init__(self, stages, h):
        self.width = stages[-1].groups * stages[-1].span
        self.stride = None
        super().__init__(stages, k=2, gadget=1, prefix=h)

    def block(self, idx):
        # The group register can have invalid encodings. Multiplication allows
        # for those patterns too. Only address the verified group range.
        bits = (self.width-1).bit_length()
        for wire in idx[bits:]:
            self.require(-wire)
        idx = idx[:bits]
        stride = 1 << len(idx)
        assert self.width <= stride < 2 * self.width
        assert self.stride in (None, stride)
        self.stride = stride
        self.length = stride << self.prefix
        super().block(idx + tuple(range(1, self.mark)))

    def history(self, i):
        if i not in range(1 << self.prefix):
            raise ValueError("bad request")
        return tuple((i >> j) & 1 for j in range(self.prefix))

    def pack(self, pairs, *, pads=0):
        """One outer word per arm. First gap in arm zero may carry a useless pad."""
        if len(pairs) != 1 << self.prefix or any(len(x) != 2 for x in pairs):
            raise ValueError("wrong number of bodies")
        if not 0 <= pads < 1 << len(pairs) or self.width == self.stride and pads:
            raise ValueError("no space for pads")
        if any(not 0 <= v < 1 << self.width for pair in pairs for v in pair):
            raise ValueError("bad active count")
        values = sum(1 << (self.stride*i+j) for i in range(len(pairs))
                     for j in range(self.width))
        outer = [sum(pair[b] << (self.stride*i) for i, pair in enumerate(pairs))
                 for b in (0, 1)]
        outer[0] |= sum(((pads >> i) & 1) << (self.stride*i+self.width)
                        for i in range(len(pairs)))
        return tuple((word, values) for word in outer)

    def receive(self, history, trials):
        rows = decode(self, trials, history)
        position = self.stride * sum(a << j for j, a in enumerate(history))
        answer = {}
        for b in (0, 1):
            part = [(w >> position) & ((1 << self.width)-1) for w in rows[b]]
            proof = choose(self.stages, self.gadget, part)
            if proof is not None:
                word = self.complete(history, b, proof)
                if not verify(self, history, b, trials[b], word):
                    raise ValueError("public lift failed")
                answer[b] = word
        return answer


def memory_rate(success, probes, degree, correction, tilt, price):
    """A finite lower bound on input information per late question, in bits.

    Probes are capped coherently. Correction uses the full l1 convention.
    """
    assert 0 <= success <= 1 and probes >= 0 and degree > 0
    assert correction >= 0 and tilt >= 0 and price >= 1
    a = tilt * price**(2*probes/degree)
    budget = cosh(a) + (correction + 1/price) * sinh(a)
    return (tilt*(2*success-1)-log(budget)) / log(2)
