"""Local tests on current pin and clause selectors and finite controls of their loss bounds."""

from fractions import Fraction as Q
from itertools import product
from math import log

from interior_selector_marginal import private
from transposing_a_strict_selector_majority import selector


class NativeTests:
    def __init__(self, pins, clauses):
        self.pins = tuple(pins)
        self.clauses = tuple(clauses)
        n = len(pins)
        if n < 3 or len(clauses) != n:
            raise ValueError("expected two selector bits per native cyclic triple")
        self.scopes = [sum(1 << ((j+k) % n) for k in range(3)) for j in range(n)]
        pin_mask = sum(b << j for j, b in enumerate(pins))
        self.pin_mask = pin_mask
        self.allowed = [scope & pin_mask for scope in self.scopes]
        self.near = [tuple((j+k) % n for k in range(-2, 3)) for j in range(n)]
        usable = [bool(clauses[j] and self.allowed[j]) and
                  all(not clauses[k] or self.allowed[k] for k in self.near[j])
                  for j in range(n)]
        self.witnesses = [next((j for j in self.near[i] if usable[j] and
                               self.allowed[j] & ~self.scopes[i] == 0), None) for i in range(n)]

    def adverse(self, j):
        n = len(self.pins)
        return (tuple(self.pins[(j+k) % n] for k in range(-1, 5)) == (1, 0, 0, 1, 1, 1)
                and tuple(self.clauses[(j+k) % n] for k in range(-3, 5)) == (1, 1, 1, 0, 0, 1, 1, 1))

    def loss(self, raw):
        return ((raw & ~self.pin_mask).bit_count()
                + sum(active and not (scope & raw) for active, scope in zip(self.clauses, self.scopes)))

    def repair(self, i, raw):
        """Lower the optimum isolated local loss if certified target i is false."""
        j = self.witnesses[i]
        if j is None or self.scopes[i] & raw:
            raise ValueError("a false native triple with a selector certificate is required")
        old_true = self.scopes[j] & raw
        if not old_true:
            allowed = self.allowed[j]
            return raw | (allowed & -allowed)
        bit = old_true & -old_true
        result = raw ^ bit
        for k in self.near[j]:
            if self.clauses[k] and self.scopes[k] & bit:
                options = self.allowed[k]
                result |= options & -options
        return result


def repairs():
    checked = 0
    n = 6
    for pins in product(range(2), repeat=n):
        for clauses in product(range(2), repeat=n):
            tests = NativeTests(pins, clauses)
            losses = [tests.loss(x) for x in range(1 << n)]
            for i, j in enumerate(tests.witnesses):
                if j is None:
                    continue
                for x in range(1 << n):
                    if tests.scopes[i] & x:
                        continue
                    y = tests.repair(i, x)
                    assert losses[y] < losses[x]
                    changes = [k for k in range(n) if (x ^ y) >> k & 1]
                    assert len(changes) <= 4
                    for k in changes:
                        assert k in {(i+d) % n for d in range(-4, 7)}
                    checked += 1
    return checked


def majority_controls():
    checks = 0
    for side in (12, 24, 48, 96):
        n = side**2//2
        for t in (False, True):
            pins = [selector(k//side, k % side, t) for k in range(n)]
            clauses = [selector(k//side+side//2, k % side, t) for k in range(n)]
            tests = NativeTests(pins, clauses)
            uncertified = tests.witnesses.count(None)
            adverse = sum(tests.adverse(i) for i in range(0, n, 6))
            if t:
                assert adverse >= n//18-2*side
            else:
                assert uncertified <= 3*side
            checks += 2*n
    return checks


def collar_and_entropy():
    d = Q(342, 341)
    # The sufficient conditional-entropy bound on the entire trit ring.
    assert 2*d**4*(d**8-1) < Q(1, 20)
    checked = 0
    for a in (338001, 591500001, 10**12):
        k = 1
        while 152000*a*3 > 1024**k-1:
            k += 1
        ratio = Q(1024**k+2, 1024**k-1)
        assert 152*a*(ratio-1) <= Q(1, 1000)
        for length in (k, k+1):
            transfer = [[(1024**length-1)//3+(i == j) for j in range(3)] for i in range(3)]
            for left, right, control in product(range(3), range(3), range(2)):
                matrix = private(control)
                actual = sum(transfer[left][u]*matrix[u][v]*transfer[v][right]
                             for u, v in product(range(3), repeat=2))
                base = ((1024**length-1)//3)**2*sum(map(sum, matrix))
                assert base <= actual <= base*ratio**2
                checked += 1
    # A literal coupled spin/Boolean ring tests the heat-bath entropy identities.
    states = tuple(product(range(2), range(2), range(3), range(3)))
    n = len(states)
    totals = [private(t or not x)[u][v]*(341+(v == u)) for x, t, u, v in states]
    pi = [Q(w, sum(totals)) for w in totals]
    p = [Q(1+(j*j+j)%23) for j in range(n)]
    p = [w/sum(p) for w in p]
    gaps = []
    for iteration in range(9):
        density = [float(x/y) for x, y in zip(p, pi)]
        local = entropy_rate = 0.0
        for i in range(4):
            keys = [x[:i]+x[i+1:] for x in states]
            for key in set(keys):
                scope = [j for j, k in enumerate(keys) if k == key]
                pp, qq = sum(p[j] for j in scope), sum(pi[j] for j in scope)
                local += sum(float(p[j])*log(density[j]*float(qq/pp)) for j in scope)
                entropy_rate += sum(float(p[j]-pi[j]*pp/qq)*log(density[j]) for j in scope)
        assert entropy_rate + 1e-13 >= local >= -1e-13
        gaps.append(entropy_rate-local)
        i = iteration % 4
        keys = [x[:i]+x[i+1:] for x in states]
        nxt = []
        for j in range(n):
            group = [k for k in range(n) if keys[k] == keys[j]]
            nxt.append(pi[j]*sum(p[k] for k in group)/sum(pi[k] for k in group))
        p = [(x+y)/2 for x, y in zip(p, nxt)]
    return checked, len(gaps)


if __name__ == '__main__':
    print("Local loss-decreasing edits", repairs(), flush=True)
    print("Ordered input selector and native tests", majority_controls(), flush=True)
    print("Physical collar comparisons and heat-bath entropy derivatives", collar_and_entropy(), flush=True)
