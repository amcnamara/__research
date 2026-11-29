"""Index the connected calibration directly from an acceptance predicate on m bits."""

from decimal import Decimal, localcontext
from fractions import Fraction
from math import prod

from check_sat_loss_at_five_row_junctions import clause_weight


class PacketRing:
    def __init__(self, bits, accept):
        self.bits = bits
        self.accept = accept
        self.seeds = 1 << bits
        self.cells = 4*self.seeds
        self.sites = 4*self.cells
        self.rows = 16*self.cells

    def active(self, cell):
        return cell < 3*self.seeds or bool(self.accept(cell % self.seeds))

    def source_row(self, index):
        cell, slot = divmod(index,16)
        assert 0 <= cell < self.cells
        if slot < 8:
            sites = (4*cell+1,4*cell+2,4*cell+3)
            pattern = 1 if slot==0 and not self.active(cell) else slot
        else:
            sites = (4*cell+1,4*((cell+1)%self.cells)+1,4*cell+4)
            pattern = slot-8
        return tuple(-v if pattern>>j&1 else v for j,v in enumerate(sites))

    def native_row(self, index, decorated):
        width, step, private = (25,7,13) if decorated else (19,5,10)
        home, at = divmod(index,width)
        original = self.source_row(home)
        anchor = self.sites+1
        base = anchor+private*home
        if at >= 3*step:
            offset = at-3*step
            target = base+1+2*(3+int(decorated))
            pad = base+private
            sign = -1 if offset & 1 else 1
            return (sign*anchor,sign*target,pad if offset<2 else -pad)
        port, offset = divmod(at,step)
        target = base+1+port*(3+int(decorated))
        vertex = anchor if port==0 else target-3-int(decorated)
        lit = original[port]
        right, helper = target+1,target+2
        rows = ((vertex,-target,lit),(-vertex,target,lit),(vertex,-target,right),(-vertex,target,right),
                (lit,right,helper),(vertex,target,target+3),(-vertex,-target,-(target+3)))
        return rows[offset]

    def optimal_bit(self, address, decorated, anchor=0):
        if address <= self.sites:
            return 0
        if address == self.sites+1:
            return anchor
        private = 13 if decorated else 10
        home, at = divmod(address-self.sites-2,private)
        original = self.source_row(home)
        if at == private-1:
            return 0
        port, offset = divmod(at,3+int(decorated))
        path = (0,int(original[0]<0),int(original[0]<0 or original[1]<0),1)
        if offset==0:
            return anchor ^ path[port+1]
        if offset==3:
            return 1 ^ anchor ^ path[port]
        return 1


def block_weights(mode, activity):
    if mode == "raw":
        return [activity]+[Fraction(1)]*7
    return [2*clause_weight(tuple(x>>j&1 for j in range(3)),activity,mode=="decorated") for x in range(8)]


def factors(weights):
    return 16*prod(weights)**2, sum(weights[x^1]/weights[x] for x in range(8))/8


def log_two(rational):
    return (Decimal(rational.numerator).ln()-Decimal(rational.denominator).ln())/Decimal(2).ln()


def score_constants(bits, mode, atom=False):
    """Return affine coefficients of the binary logarithm in the number of accepting inputs."""
    t = Fraction(1,1<<256)
    base, ratio = factors(block_weights(mode,t))
    k = 1<<bits
    offset = int(mode!="raw")+4*k*log_two(base)+k*log_two(ratio)
    step = -log_two(ratio)
    if atom:
        offset, step = -256*7*k-offset, -256-step
    return offset, step


def recover_count(bits, mode, log_estimate, atom=False):
    with localcontext() as ctx:
        ctx.prec = 80+(bits+2)*30103//100000
        offset,step = score_constants(bits,mode,atom)
        return int(((Decimal(log_estimate)-offset)/step).to_integral_value())
