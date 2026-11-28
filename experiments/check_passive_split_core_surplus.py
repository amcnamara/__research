"""Check passive-start surplus barriers directly on the ternary split-walk printer."""

from fractions import Fraction as F
from random import Random

from check_quiet_clone_flips import canonical
from failed_clause_walk_on_paired_expander_sites import frontend, oriented_graph
from split_core_passage_transcript import loss_at, row_test
from walking_after_mandatory_occurrence_splitting import SplitRows


class CoreCounts:
    def __init__(self, k):
        self.k = k
        self.model = SplitRows(frontend(k, oriented_graph(k, Random(1843 + k))))
        model = self.model
        self.masks = [sum(1 << (v-1) for name in (2*i+1, 2*i+2) for v in model.fibers[name])
                      for i in range(2*k)]
        self.all_core = sum(self.masks)
        self.owner = {v: i for i in range(2*k) for name in (2*i+1, 2*i+2) for v in model.fibers[name]}
        self.inlets = sum(1 << (v-1) for row in model.effective[8*k:model.work_count] for v in row[1:])
        self.rows = [(row_test(row), row) for row in model.printed]
        self.work = [(row_test(row), row) for row in model.effective[:model.work_count]]

    def counts(self, word):
        return (word & self.all_core).bit_count(), sum(bool(word & mask) for mask in self.masks)

    def printed_drift(self, word):
        ones, active = self.counts(word)
        marked = ds = dr = 0
        for (mask, corner), row in self.rows:
            if word & mask == corner:
                for lit in row:
                    after = word ^ (1 << (abs(lit)-1))
                    s, r = self.counts(after)
                    ds += s - ones
                    dr += r - active
                    marked += 1
        return ds, dr, marked

    def check_inequality(self, word):
        sizes = [(word & mask).bit_count() for mask in self.masks]
        ones, active = self.counts(word)
        singles = sizes.count(1)
        inlet_charge = sum((word & mask & self.inlets).bit_count()*(1 if n == 1 else 6)
                           for mask, n in zip(self.masks, sizes))
        required = 10*sum(max(0, n-2) for n in sizes) + inlet_charge
        native = 5*singles
        for j, ((mask, corner), row) in enumerate(self.work):
            if word & mask != corner:
                continue
            if j >= 8*self.k:
                tail = sizes[self.owner[-row[0]]]
                head = sizes[self.owner[row[1]]]
                native += 4 + 5*(tail == 1) - 10*(head == 0)
            elif j % 8 < 2:
                native += -4 + 5*(sizes[self.owner[-row[0]]] == 1)
        ds, dr, marked = self.printed_drift(word)
        assert native == 4*ds - 5*dr
        assert native + 4*(4*ones - 5*active) >= required
        return marked

    def outlets(self, singles, doubles):
        word = 0
        for i in range(singles+doubles):
            fiber = self.model.fibers[2*(self.k + i) + 1]
            word |= 1 << (fiber[4]-1)
            if i >= singles:
                word |= 1 << (fiber[5]-1)
        return word


def neutral_site_words(width):
    checks = 0
    for raw in range(1 << (2*width)):
        live = raw.bit_count()
        ds = dr = 0
        for core in range(2):
            for j in range(width):
                left = core*width + j
                right = core*width + (j+1) % width
                if (raw >> left) & 1 and not (raw >> right) & 1:
                    for slot in (left, right):
                        after = raw ^ (1 << slot)
                        ds += after.bit_count() - live
                        dr += bool(after) - bool(raw)
        assert ds == 0 and dr == -int(live == 1)
        checks += 1
    return checks


def printed_and_sharp():
    rng = Random(71109)
    cases = marks = sharp = 0
    for k in (4, 9, 16):
        counts = CoreCounts(k)
        model = counts.model
        initial = sum(b << i for i, b in enumerate(canonical(model, k)))
        assert counts.counts(initial) == (10*k, 2*k)
        for word in [initial, 0, *(rng.getrandbits(model.sites) for _ in range(90))]:
            marks += counts.check_inequality(word)
            cases += 1
        for active in range(1, k+1):
            for doubles in range(active + 1):
                word = counts.outlets(active-doubles, doubles)
                assert counts.counts(word) == (active+doubles, active)
                ds, dr, _ = counts.printed_drift(word)
                assert 4*ds - 5*dr == -4*(4*(active+doubles) - 5*active)
                for r in (F(0), F(1,8), F(1,4), F(1,3), F(1,2), F(1)):
                    assert ds - (1+r)*dr == active-(3+4*r)*doubles
                    sharp += 1
            single = counts.outlets(active, 0)
            repaired = counts.outlets(active - (active+3)//4, (active+3)//4)
            s, a = counts.counts(repaired)
            assert (single ^ repaired).bit_count() == (active+3)//4 and 4*s >= 5*a
        h = k//6
        passing = sum(1 << (v-1) for i in range(h) for v in model.fibers[2*(k+i)+1])
        assert loss_at([test for test, _ in counts.rows], passing) == 2*h < F(k,2)
        s, a = counts.counts(passing)
        assert 4*s-5*a == 19*h
    assert F(512,2048) / (1-F(4,2048)) < F(2,3)
    return cases, marks, sharp


if __name__ == "__main__":
    print("All pairs of native core-fiber words", neutral_site_words(6) + neutral_site_words(7))
    print("Printed words, marked moves and attaining drift tests", printed_and_sharp())
