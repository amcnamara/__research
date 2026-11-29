"""Direct tests of the homogeneous work losses and the likelihood cost of their clean writes."""

from fractions import Fraction as Q
from math import ceil, isqrt, log
from random import Random

from cold_native_port_histories import native_rows
from native_loss_after_pin_reversal import trailing_rows
from sampler_cut_mixtures import mgg_edges


class PrintedWork:
    def __init__(self, n):
        self.n = n
        self.side = isqrt(2*n-1)+1
        self.hosts = self.side**2
        self.selectors = set(range(2*n, 2*n+self.hosts))
        self.count, all_rows = native_rows(n, 1, 1)
        self.rows = []
        self.incident = [0]*self.count
        for row in all_rows:
            if row.probe or all(v in self.selectors for v in row.controls):
                continue
            mask = sum(1 << v for v in row.controls)
            forbidden = sum(value << v for value, v in zip(row.forbidden, row.controls))
            bit = 1 << len(self.rows)
            self.rows.append((mask, forbidden))
            for v in row.controls:
                self.incident[v] |= bit
        self.clauses = trailing_rows(n)

    def failed(self, word):
        return sum(1 << j for j, (mask, forbidden) in enumerate(self.rows)
                   if (word & mask) == forbidden)

    def homogeneous(self, word, label):
        raw = [(word >> i) & 1 for i in range(self.n)]
        gates = [(word >> (self.n+i)) & 1 for i in range(self.n)]
        rewards = (word >> (2*self.n+self.hosts)).bit_count()
        wrong = sum(g != (label and not raw[first]) for g, (first, _, _) in zip(gates, self.clauses))
        tails = sum(g and not (raw[v] or raw[w]) for g, (_, v, w) in zip(gates, self.clauses))
        return wrong+tails+(1-label)*(sum(raw)+rewards)


def clean_work():
    words = fair = sensitive = 0
    for n in (3, 6):
        printing = PrintedWork(n)
        mask = sum(1 << i for i in printing.selectors)
        work = [i for i in range(printing.count) if i not in printing.selectors]
        for label in (0, 1):
            for raw_gates in range(1 << (2*n)):
                rewards = (0x5555 ^ raw_gates) & ((1 << printing.hosts)-1)
                word = raw_gates | label*mask | (rewards << (2*n+printing.hosts))
                failed = printing.failed(word)
                assert failed.bit_count() == printing.homogeneous(word, label)
                words += 1
                for i in work:
                    if failed & printing.incident[i]:
                        continue
                    after = printing.failed(word ^ (1 << i))
                    assert (after & failed) == failed
                    changed = after ^ failed
                    assert (changed & ~printing.incident[i]) == 0
                    if changed:
                        assert after.bit_count() >= failed.bit_count()+1
                        sensitive += 1
                    else:
                        fair += 1
    return words, fair, sensitive


def changed_phases():
    rng = Random(684791)
    checked = 0
    for side in (12, 24):
        n = side**2//2
        printing = PrintedWork(n)
        edges = mgg_edges(side)
        labels = sorted(printing.selectors)
        mask = sum(1 << v for v in labels)
        for _ in range(120):
            minority = set(rng.sample(range(side**2), rng.randrange(1, side**2//2)))
            flipped = sum(1 << labels[i] for i in minority)
            cut = sum((i in minority) != (j in minority) for i, j in edges)
            assert 5*cut >= 2*len(minority)
            for b in (0, 1):
                original = (rng.getrandbits(printing.count) & ~mask) | b*mask
                costs = (printing.homogeneous(original, b), printing.failed(original ^ flipped).bit_count())
                for j in (3, 16, 512):
                    assert costs[1]+j*cut >= costs[0]+j*cut-5*len(minority)
                    if j >= 16:
                        assert costs[1]+j*cut >= costs[0]
                    checked += 1
    return checked


def budgets():
    g, a, jmax = Q(1, 3500), 591500000, 10**22
    z, eta = Q(1, 10**45), Q(1, 10**24)
    u, t = 200, 200000
    native_q = g/18000000
    first = ceil(2*log(10**8/float(native_q)))+4
    assert jmax >= 10**8*(first+1)/native_q
    assert Q(1, 10**50) < native_q/(10**11*(first+1))
    assert 20*(Q(1, 10**50)+(t+u+4)*Q(1, 10**30)*Q(1, 2**200)) < z
    # log(2)<0.7 and exp(-x) <=2^{-floor(x/0.7)}.
    assert 2*Q(1, 2**int(Q(t, 2700)*10/7))+24306*eta < Q(1, 10**18)
    assert 2*Q(1, 2**int(Q(800, 7))) < Q(1, 10**30)
    assert 360*2*z < Q(1, 10**36)/2
    assert 280*(4*z+6*Q(1, 10**30)) < Q(1, 10**25)/2
    assert (8*jmax+5)*z < Q(1, 10**18)
    assert Q(2, 5)*3/600 > g/4
    assert Q(a, 2560)*(g/4-2*Q(1, 10**18))-3 >= a*g/15000
    assert 300*jmax*Q(1, 2**int(Q(1800, 7))) < g/10**9
    assert 6*Q(1, 10**42)*jmax+3*Q(1, 10**15) < g/10**7
    assert Q(1, 10**7)+Q(2, 341*10**6) < Q(1, 10**6)
    assert Q(1, 100000)+Q(1, 10**6) < Q(1, 15000)
    return 14


if __name__ == "__main__":
    print("Homogeneous printed words, clean fair writes and clean sensitive writes", clean_work())
    print("Full template and minority-cut loss comparisons", changed_phases())
    print("Extremal parameter and warm-up budgets", budgets())
