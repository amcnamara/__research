"""Full known-layout sampling with 16-state heat-bath updates of the four-corner cells."""

from fractions import Fraction as F
from functools import lru_cache
from math import prod
from random import SystemRandom

from crossed_control_rows_on_the_xor_path import GAIN,chart_remainder
from known_parent_xor_gas import BITS,chart_selector
from passive_packet_perfect_sample import coin,weighted_index
from physical_xor_parent_law import decode_gate_body
from planar_rewards_from_printed_rows import opposed_cycle_coordinates
from relative_readouts_on_frustrated_grids import physical_repetition
from repeated_connectors_on_the_physical_grid import (
    connector_from_inventory,free_neighbor_degree,physical_grid_sweeps)
from xor_output_parity_path import ParityStage


def original_cell_bounds():
    """Rational bounds for one cell of the registered grid, uniform in the grid size."""
    a,j,spacer = 200000,190,190
    theta,zeta,_ = chart_remainder(a,j,spacer)
    h,_ = physical_repetition(a,j,spacer)
    g = GAIN*theta
    xi = F(1,1 << (96*(2*j//5-5)))
    sites = 40*h+40
    zone = sites*(120*xi+1008*a*theta)
    # The size-weighted sum beyond singletons in the log of the active gas.
    tail = F(1024,7)*zeta*zone
    canonical = 2*F(3,5)**(121*24)
    mixed = 8*tail+4*120*sites*xi+64*g+4*canonical
    span = 4*(10*h+8)*g+2*tail+2*120*sites*xi+2*canonical
    return h,mixed,span


def cell_syndrome_map(path_count,first,last,cells):
    """Map each physical parity to an orientation bit and its affine offset."""
    _,coordinates,count = opposed_cycle_coordinates(path_count,first,last)
    cells = tuple(tuple(cell) for cell in cells)
    if not cells or any(len(cell) != 4 for cell in cells):
        raise ValueError("each four-corner cell must name four distinguished physical parities")
    positions = {}
    for i,cell in enumerate(cells):
        for j,site in enumerate(cell):
            if site not in coordinates:
                raise ValueError("a corner must name a physical parity in the matching")
            cycle,offset = coordinates[site]
            if cycle in positions:
                raise ValueError("two corners refer to the same matching cycle")
            positions[cycle] = (4*i+j,offset)
    if len(positions) != count:
        raise ValueError("the corners must cover all matching cycles")
    return tuple((positions[cycle][0],offset ^ positions[cycle][1])
                 for cycle,offset in (coordinates[v] for v in range(path_count)))


def small_support_trial(gas,rng):
    """Accept the marked product envelope and return its occupied sites or None."""
    sites = {v for v,r in enumerate(gas.rates) if coin(r/(1+r),rng)}
    remaining = sites.copy()
    while remaining:
        root = min(remaining)
        component = {root}
        frontier = [root]
        remaining.remove(root)
        while frontier:
            fresh = remaining.intersection(gas.ports[frontier.pop()])
            remaining.difference_update(fresh)
            component.update(fresh)
            frontier.extend(fresh)
        if not gas.thin(frozenset(component),rng):
            return None
    return sites


def actual_cell_choice(candidates):
    """Draw among sixteen fully pinned words with their true, both-phase physical masses."""
    options = [(word,stage,b) for word,stage in candidates for b in BITS]
    prefactors = [stage.reference(b) for _,stage,b in options]
    # The host and product envelope are common to all candidates and both phases.
    gas_for = lru_cache(maxsize=len(options))(lambda i:options[i][1].gas(options[i][2]))
    small = sum(gas_for(0).rates) <= F(1,2)
    choose = ((lambda rng:weighted_index(prefactors,rng)) if small else
              chart_selector([gas_for(i) for i in range(len(options))],prefactors))

    def draw(rng):
        while True:
            i = choose(rng)
            word,stage,b = options[i]
            gas = gas_for(i)
            if small:
                support = small_support_trial(gas,rng)
                if support is None:
                    continue
            else:
                support = frozenset().union(*gas.sample(gas.host,rng))
            tau,_ = stage.base.objects(b,support)
            if b == int(2*sum(tau) > stage.base.n):
                return word
    return draw


def horizon(free,bits,sweeps=2):
    if free < 1 or bits < 0 or sweeps < 1:
        raise ValueError("a positive cell count and sweep bound and nonnegative precision are required")
    return sweeps*free*(4096*free+bits+(free-1).bit_length()+4)


def residual_weights(masses,steps,bits):
    """Exact integer residual for a uniform start and 16-state random-site heat bath."""
    count = len(masses)
    width = (count-1).bit_length()
    if width < 4 or width%4 or count != 1 << width or min(masses) <= 0:
        raise ValueError("expected all positive masses of a power-of-sixteen grid")
    if steps < 0 or bits < 1:
        raise ValueError("invalid horizon or residual probability")
    cells = width//4
    rows = []
    for site in range(cells):
        shift = 4*site
        mask = 15 << shift
        for base in range(count):
            if base & mask:
                continue
            row = tuple(base | (v << shift) for v in range(16))
            rows.append((row,sum(masses[w] for w in row)))
    # One common denominator controls the size of every intermediate integer.
    denominator = cells*prod(weight for _,weight in rows)
    factors = [(row,denominator//(cells*total)) for row,total in rows]
    mass = [1]*count
    for _ in range(steps):
        next_mass = [0]*count
        for row,scale in factors:
            share = scale*sum(mass[w] for w in row)
            for w in row:
                next_mass[w] += share*masses[w]
        mass = next_mass
    common = count*denominator**steps
    target = sum(masses)
    inverse = 1 << bits
    residual = [inverse*w*common-(inverse-1)*target*a for w,a in zip(masses,mass)]
    if min(residual) < 0 or sum(residual) != target*common:
        raise ValueError("the selected horizon does not certify a positive correction")
    return residual


class PhysicalGridCells:
    def __init__(self,body,path_edges,first,last,cells,copies=24,*,connector_repetition=1,
                 cell_shape=None):
        if type(connector_repetition) is not int or connector_repetition < 1:
            raise ValueError("the connector repetition must be a positive integer")
        self.connector_repetition = connector_repetition
        self.body = body
        self.copies = copies
        self.path_edges = tuple(tuple(sorted(edge)) for edge in path_edges)
        self.mapping = cell_syndrome_map(len(self.path_edges),first,last,cells)
        expected = {tuple(sorted(body.stage.reads[g])) for g,group in enumerate(body.stage.base.groups)
                    if group.kind == "copy"}
        if set(self.path_edges) != expected or len(self.path_edges) != len(expected):
            raise ValueError("the public parity order must cover every path edge once")
        self.cells = (max(i for i,_ in self.mapping)+1)//4
        if cell_shape is not None and (len(cell_shape)!=2 or min(cell_shape)<1 or prod(cell_shape)!=self.cells):
            raise ValueError("the row-major shape must match the supplied four-corner cells")
        self.cell_shape = cell_shape
        self.booleans = len(body.parent_ids)+len(body.selector_ids)+sum(map(len,body.work_ids))
        self.update = lru_cache(maxsize=2*self.cells)(self.prepare_update)

    def individual(self,word):
        target = {edge:((word >> i) & 1) ^ offset
                  for edge,(i,offset) in zip(self.path_edges,self.mapping)}
        return ParityStage(self.body.stage,target,self.copies)

    def prepare_update(self,base,site):
        mask = 15 << (4*site)
        if base & mask or not 0 <= site < self.cells:
            raise ValueError("the chosen cell must be clear in the exterior")
        words = [base | (a << (4*site)) for a in range(16)]
        return actual_cell_choice([(word,self.individual(word)) for word in words])

    def draw_word(self,rng=None,pins=None):
        rng = SystemRandom() if rng is None else rng
        pins = dict(pins or {})
        if any(not 0 <= i < self.cells or not 0 <= x < 16 for i,x in pins.items()):
            raise ValueError("invalid four-corner cell pin")
        fixed = sum(x << (4*i) for i,x in pins.items())
        free = [i for i in range(self.cells) if i not in pins]
        if not free:
            return fixed
        if len(free) == 1:
            return self.update(fixed,free[0])(rng)
        def lift(compact):
            return fixed | sum(((compact >> (4*j)) & 15) << (4*i) for j,i in enumerate(free))
        bits = self.booleans+16*len(free)+16
        degree = free_neighbor_degree(free,self.cell_shape)
        steps = horizon(len(free),bits,physical_grid_sweeps(self.connector_repetition,degree))
        if not rng.getrandbits(bits):
            masses = [self.individual(lift(w)).exact_count() for w in range(16**len(free))]
            return lift(weighted_index(residual_weights(masses,steps,bits),rng))
        word = lift(rng.getrandbits(4*len(free)))
        for _ in range(steps):
            site = rng.choice(free)
            word = self.update(word & ~(15 << (4*site)),site)(rng)
        return word

    def sample_exact(self,rng=None,pins=None):
        rng = SystemRandom() if rng is None else rng
        word = self.draw_word(rng,pins)
        return self.body.named_draw(*self.individual(word).prepare_full_sampler()(rng))


def from_grid_cell_clauses(clauses,spacer,demand_after,path_edges,first,last,cells,
                           parent_pins=None,demand_step=None,*,cell_shape=None):
    """Use received row order, printed parent-pair names and the two public matching layers."""
    body = decode_gate_body(clauses,spacer,demand_after,parent_pins,demand_step)
    index = {name:i for i,name in enumerate(body.parent_ids)}
    edges = [(index[u],index[v]) for u,v in path_edges]
    connector = 1 if cell_shape is None else connector_from_inventory(len(edges),*cell_shape)
    return PhysicalGridCells(body,edges,first,last,cells,connector_repetition=connector,
                             cell_shape=cell_shape)
