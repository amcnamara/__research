"""Named original switch queries for the fixed-candidate distance on a two-lane clock."""

from math import comb

from addressing_every_field_of_a_public_hall_candidate import last_block
from fixed_candidate_distances_on_succinct_hall_boards import SubdividedCandidateBoard


class TwoLaneClock:
    def __init__(self, length, swap, *, spare_pair=False):
        if length < 1:
            raise ValueError("Expected at least one adjustable tick")
        self.length = length
        self.swap = swap
        self.half = length+1
        self.period = 2*self.half
        self.s = 2*self.half
        self.t = self.s+1
        self.side = 2*self.period+2*spare_pair

    def successor_rule(self, row):
        """Baseline successor and optional source bit that exchanges its lane."""
        if not 0 <= row < self.side:
            raise ValueError("Invalid original row")
        tick, lane = divmod(row, 2)
        if tick >= self.period:
            return row ^ 1, None
        step = (tick+self.half) % self.period
        forward = min(step, self.period-1-step)
        baseline = 2*((tick+1) % self.period)+lane
        return baseline, (forward-1 if forward else None)

    def successor(self, row):
        baseline, index = self.successor_rule(row)
        return baseline if index is None else baseline ^ int(self.swap(index))


class TwoLaneBoard(SubdividedCandidateBoard):
    def __init__(self, length, swap, *, spare_pair=False, extra=None):
        super().__init__(TwoLaneClock(length, swap, spare_pair=spare_pair), extra=extra)
        self.V = 2*self.side+2
        self.edges = comb(self.V, 2)
        self.body = 154*24*(7*self.edges+1)
        self.clauses = self.body+8*self.edges

    def final_row(self, left, column):
        """One-based final clause rank for the indicated original cross edge."""
        n = self.side
        if not (0 <= left < n and 0 <= column < n):
            raise ValueError("Invalid cross edge")
        start = left*(2*self.V-left-1)//2
        return self.body+8*(start+n+column-left)

    def cell_rule(self, row, column):
        """The missing-cell bit is the baseline XOR at most one source bit."""
        if not (0 <= row < self.side and 0 <= column < self.side):
            raise ValueError("Invalid board cell")
        base = self.t if row == self.s else row
        if column == base:
            return 1, None
        if base == 0:
            return int(column == self.original.side), None
        if self.original.side <= base < self.side-1:
            return int(column == base+1), None
        baseline, index = self.original.successor_rule(0 if base == self.side-1 else base)
        moving = index if column in (baseline, baseline ^ 1) else None
        return int(column == baseline), moving

    def inspected_clause(self, row_id):
        """Return (enabled on zero, controlling bit) at a final switch; public rows give None."""
        if not 1 <= row_id <= self.clauses:
            raise ValueError("Invalid original clause rank")
        if row_id <= self.body or (row_id-self.body) % 8:
            return None
        e = (row_id-self.body)//8-1
        start = lambda a: a*(2*self.V-a-1)//2
        left = last_block(self.V-1, e, start)
        end = left+1+e-start(left)
        if end >= 2*self.side:
            return 0, None
        if end < self.side or left >= self.side:
            return 1, None
        missing, index = self.cell_rule(left, end-self.side)
        return 1-missing, index

    def toggle_rows(self, index):
        """Every physical clause whose literal triple changes at this source-bit toggle."""
        clock = self.original
        if not 0 <= index < clock.length:
            raise ValueError("Invalid swap address")
        rows = []
        for step in (index+1, clock.period-2-index):
            tick = (step+clock.half) % clock.period
            for lane in (0, 1):
                old_row = 2*tick+lane
                row = self.side-1 if old_row == 0 else old_row
                for next_lane in (0, 1):
                    column = 2*((tick+1) % clock.period)+next_lane
                    rows.append(self.final_row(row, column))
        return tuple(rows)

    def representative(self, index):
        """One physical switch whose negative second sign is the named swap bit."""
        clock = self.original
        if not 0 <= index < clock.length:
            raise ValueError("Invalid swap address")
        tick = (clock.half+1+index) % clock.period
        return self.final_row(2*tick, 2*((tick+1) % clock.period))

    def witness_prefix(self, i, primitive):
        """Prefix count for the legal t-cycle selection given x_j=p(j) XOR p(j+1)."""
        if not 0 <= i <= self.V:
            raise ValueError("Invalid vertex prefix")
        clock = self.original
        first = int(primitive(0))
        truth = first ^ int(primitive(clock.length))

        def union_count(stop):
            active = min(stop, 2*clock.period)
            tick, partial = divmod(active, 2)
            both = tick
            if partial:
                step = (tick+clock.half) % clock.period
                k = max(0, min(step, clock.period-step)-1)
                # The t-cycle starts in lane one. A toggled initial segment reaches lane zero.
                both += first ^ int(primitive(k))
            # Omit any neutral two-cycle and take all fresh names exactly on odd total parity.
            return both+max(0, stop-clock.side)*truth

        left = min(i, self.side)
        right = min(max(0, i-self.side), self.side)
        return union_count(left)+int(self.s < left)+right-union_count(right)
