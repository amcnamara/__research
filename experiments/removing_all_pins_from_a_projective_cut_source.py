"""Enforce arbitrarily many point pins using ordinary signed lines in a larger projective space."""

from functools import cached_property

from dual_channel_decoding_for_an_affine_bank_of_ors import walsh
from projective_line_native_profiles import ProjectiveLines


class ExteriorProjectivePrint:
    def __init__(self, core, pins, factor=32, core_signs=0):
        if type(factor) is not int or factor<2 or factor & (factor-1):
            raise ValueError("use a binary-space enlargement factor")
        if core.order<4 or not 0<=core_signs<1 << len(core.lines):
            raise ValueError("expected signed projective core lines")
        if any(type(p) is not int or not 1<=p<core.order or b not in (0,1) for p,b in pins.items()):
            raise ValueError("pin only named Boolean sites in the core")
        self.core,self.pins,self.core_signs = core,dict(pins),core_signs
        self.order = factor*core.order
        self.points = self.order-1
        self.line_count = self.points*(self.points-1)//6
        self.mixed_per_site = (self.order-core.order)//2
        self.exterior_price = self.order//6-2*(core.order-1)
        self.pin_price = self.mixed_per_site-(core.order//2-1)
        self.balance = {}
        for h in range(1,core.order):
            if h not in pins:
                self.balance[h] = next(m for m in range(1,core.order) if not (m&h).bit_count()%2)
        self.constant = len(self.balance)*self.mixed_per_site//2
        self.pin_mask = sum(1 << (p-1) for p in pins)
        self.pin_bits = sum(b << (p-1) for p,b in pins.items())

    def signed_lines(self):
        h = self.core.order
        for a in range(1,self.order):
            for b in range(a+1,self.order):
                c = a^b
                if b>=c:
                    continue
                if c<h:
                    sign = self.core_signs>>self.core.index[a,b,c]&1
                elif a<h:
                    sign = self.pins[a] if a in self.pins else (self.balance[a]&b).bit_count()%2
                else:
                    sign = 0
                yield (a,b,c),sign

    def raw_rows(self, joined=False):
        """Stream the actual zero-pin source as one quartet block or as three-port joins."""
        inner = ProjectiveLines(4) if joined else None
        if joined:
            templates = [inner.raw_rows(0),inner.raw_rows(inner.stars[3])]
        for j,(line,bit) in enumerate(self.signed_lines()):
            if joined:
                first_private = self.order+12*j
                names = (0,*line,*range(first_private,first_private+12))
                for row in templates[bit]:
                    yield tuple(-names[-v] if v<0 else names[v] for v in row)
            else:
                for corner in range(8):
                    if corner.bit_count()%2!=bit:
                        yield tuple(-a if corner>>i&1 else a for i,a in enumerate(line))

    @cached_property
    def point_stars(self):
        """Bit-packed line columns for repeated literal parity evaluations at moderate widths."""
        nbytes = (self.line_count+7)//8
        columns = [bytearray(nbytes) for _ in range(self.order)]
        signs = bytearray(nbytes)
        for j,(line,bit) in enumerate(self.signed_lines()):
            byte,shift = divmod(j,8)
            flag = 1 << shift
            if bit:
                signs[byte] |= flag
            for a in line:
                columns[a][byte] |= flag
        return int.from_bytes(signs,"little"),tuple(int.from_bytes(col,"little") for col in columns)

    def loss(self, word):
        if type(word) is not int or not 0<=word<1<<self.points:
            raise ValueError("expected a complete projective point word")
        syndrome,columns = self.point_stars
        while word:
            bit = word & -word
            syndrome ^= columns[bit.bit_length()]
            word ^= bit
        return syndrome.bit_count()

    def phase(self, label):
        if type(label) is not int or not 0<=label<self.order:
            raise ValueError("expected an additive phase label")
        return sum(((label&a).bit_count()%2) << (a-1) for a in range(1,self.order))

    def good_word(self, relative_core, label=0):
        if (relative_core & self.pin_mask)!=self.pin_bits or not 0<=relative_core<1<<self.core.points:
            raise ValueError("the reference word must respect the core pins")
        return self.phase(label)^relative_core

    def repair(self, word):
        if type(word) is not int or not 0<=word<1<<self.points:
            raise ValueError("expected a complete projective point word")
        inner_mask = (1<<self.core.points)-1
        exterior = [0]*self.core.order + [1-2*(word>>(a-1)&1) for a in range(self.core.order,self.order)]
        correlations = walsh(exterior)
        best_label = max(range(self.order),key=correlations.__getitem__)
        phase = self.phase(best_label)
        relative = word^phase
        exterior_edits = (relative & ~inner_mask).bit_count()
        core_word = relative & inner_mask
        pinned_edits = ((core_word ^ self.pin_bits)&self.pin_mask).bit_count()
        corrected = core_word & ~self.pin_mask | self.pin_bits
        return phase^corrected,corrected,exterior_edits,pinned_edits

    def minimum_joined_sources(self, outer_word):
        """Attain seven times this outer loss on the actual named inner-block variables."""
        inner = ProjectiveLines(4)
        sources = {a:outer_word>>(a-1)&1 for a in range(1,self.order)}
        for j,(line,_) in enumerate(self.signed_lines()):
            x,y,z = (sources[a] for a in line)
            local = inner.linear[x+2*y] ^ ((x^y^z) << 2)
            first_private = self.order+12*j
            sources.update((first_private+a-4,local>>(a-1)&1) for a in range(4,16))
        return sources
