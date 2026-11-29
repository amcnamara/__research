"""Construct an original 3/32 passer from an exposed affine law of a quaternary core."""

from collections import Counter, deque
from dataclasses import dataclass
from functools import reduce
from operator import xor

from affine_orbit_tests_for_native_pair_merges import coordinate_solver, insert
from affine_residuals_at_five_row_junctions import independent_pins
from affine_selector_fourier_groups import affine_space
from recovering_quaternary_addition_from_signed_packets import DIGITS, signed_packet
from residual_loss_after_xor_extraction import restrict_character, walsh_eighths
from sampling_closed_quaternary_additions import named_digit_word
from sampling_separable_native_loss import active_bits
from solving_one_quaternary_tree_with_shared_leaf_labels import AlignedForestLaw, AlignedForestSource


def literal_loss(rows, word):
    return sum(not any(((word >> (abs(lit)-1)) & 1) ^ (lit < 0) for lit in row) for row in rows)


def covering_terms(spectrum, basis):
    """Shorten an all-ones representation on faithful coordinate projections (Crowston et al.)."""
    if not basis:
        return [], 0
    pivots = {}
    for a in basis:
        insert(pivots,a)
    axes = sum(1 << i for i in pivots)
    projected = {a & axes:a for a in spectrum if a}
    degree = max(p.bit_count() for p in projected)
    basis_images = [a & axes for a in basis]
    indices = coordinate_solver(basis_images)(axes)
    chosen = [basis_images[i] for i in active_bits(indices)]
    # Each substitution preserves the total and independence, and reduces the number of summands.
    while True:
        solve = coordinate_solver(chosen)
        available = set(chosen)
        for direction in projected:
            if direction in available:
                continue
            try:
                expression = solve(direction)
            except KeyError:
                continue
            chosen = [a for j,a in enumerate(chosen) if not (expression >> j) & 1]+[direction]
            break
        else:
            return [projected[a] for a in chosen], degree


@dataclass(frozen=True)
class ScoredWord:
    word: int
    loss: int
    mean_eighths: int
    rank: int
    support: int
    isolated: tuple
    gain_eighths: int


def round_chart(rows, forms):
    """Minimize the verified conditional mean after simultaneously pinning isolated terms."""
    spectrum = walsh_eighths(rows,forms)
    basis,graph_pins = independent_pins(dict(sorted(spectrum.items())))
    rank = len(basis)
    cover_pins,_ = covering_terms(spectrum,basis)
    menus = [graph_pins,cover_pins]
    if rank:
        menus.append([max((a for a in spectrum if a),key=lambda a: abs(spectrum[a]))])
    selected = max(menus,key=lambda pins: sum(abs(spectrum[a]) for a in pins))
    mean = spectrum.get(0,0)
    gain = sum(abs(spectrum[a]) for a in selected)
    dim = max((f.bit_length()-1 for f in forms.values()),default=0)
    _,coordinates = affine_space(max(0,dim),[(a,int(spectrum[a] > 0)) for a in selected])
    restricted = {v: reduce(xor,(coordinates[i] for i in active_bits(f >> 1)), f & 1)
                  for v,f in forms.items()}
    terms = walsh_eighths(rows,restricted)
    if terms.get(0,0) != mean-gain:
        raise AssertionError("the isolated pin set included another supported direction")
    while any(terms):
        direction = max((a for a in terms if a),key=lambda a: abs(terms[a]))
        terms,restricted = restrict_character(terms,restricted,direction,int(terms[direction] > 0))
    word = sum((f & 1) << (v-1) for v,f in restricted.items())
    cost = literal_loss(rows,word)
    if 8*cost != terms.get(0,0):
        raise AssertionError("Walsh rounding failed the original signed rows")
    return ScoredWord(word,cost,mean,rank,len(spectrum)-int(0 in spectrum),tuple(selected),gain)


class CarryExterior:
    """Recover the true packet tables, peel transparent registers, or compute a full named orbit."""

    def __init__(self, core, exterior, *, names=None):
        self.core = tuple(map(tuple,core))
        self.exterior = tuple(map(tuple,exterior))
        self.rows = self.core+self.exterior
        if not self.core or any(len(row) != 3 or any(type(x) is not int or not x for x in row)
                                or len({abs(x) for x in row}) != 3
                                for row in self.rows):
            raise ValueError("a nonempty carry core and proper ordinary ternaries are required")
        width = max(abs(lit) for row in self.rows for lit in row)
        self.source = AlignedForestSource(self.core,names=width if names is None else names)
        self.exposed = {abs(x) for row in self.exterior for x in row}

    def _peeling(self, protected):
        source = self.source
        incidence = [{v for v,_ in ports} for ports in source.uses]
        blocked = {e for e,pair in enumerate(source.registers) if protected.intersection(pair)}
        leaves = deque(e for e,uses in enumerate(incidence) if len(uses) == 1 and e not in blocked)
        order,pivots = [],{}
        while leaves:
            e = leaves.popleft()
            if len(incidence[e]) != 1:
                continue
            v, = incidence[e]
            order.append(v)
            pivots[v] = e
            for edge in source.tables[v].ports:
                incidence[edge].remove(v)
                if len(incidence[edge]) == 1 and edge not in blocked:
                    leaves.append(edge)
        return (order,pivots) if len(order) == len(source.tables) else None

    def _extend(self, peeled, terminal_word):
        source = self.source
        order,pivots = peeled
        solved = set(pivots.values())
        free = {e: sum(((terminal_word >> (v-1)) & 1) << j for j,v in enumerate(pair))
                for e,pair in enumerate(source.registers) if e not in solved}
        values = source._finish(free.items(),order,pivots)
        padding = sum(((terminal_word >> (v-1)) & 1) << j for j,v in enumerate(source.padding))
        return named_digit_word(source.registers,source.tables,source.padding,values,padding)

    def transparent_word(self):
        source = self.source
        if any(self.exposed.intersection(table.helpers) for table in source.tables):
            return None
        peeled = self._peeling(self.exposed)
        if peeled is None:
            return None
        forms = {v:1 << (i+1) for i,v in enumerate(sorted(self.exposed))}
        result = round_chart(self.exterior,forms)
        return self._checked(result,self._extend(peeled,result.word))

    def first_core_word(self):
        source = self.source
        if all(0 in table.fills for table in source.tables):
            return named_digit_word(source.registers,source.tables,source.padding,
                                    [0]*len(source.registers))
        peeled = self._peeling(set())
        if peeled is not None:
            return self._extend(peeled,0)
        # Keep the fallback polynomial even on a source with an intractable root space.
        if 2*len(source.roots) <= max(8,len(self.rows).bit_length()):
            return AlignedForestLaw(self.core,names=source.names).witness()
        return None

    def translation_forms(self, word):
        source = self.source
        if type(word) is not int or not 0 <= word < 1 << source.names or literal_loss(self.core,word):
            raise ValueError("the orbit needs an actual perfect named core assignment")
        equations = []
        for table in source.tables:
            names = tuple(v for e in table.ports for v in source.registers[e])+table.helpers
            atoms = {d | (h << 6) for d,h in table.fills.items()}
            first = min(atoms)
            shifts = [a ^ first for a in atoms if all((a ^ first ^ x) in atoms for x in atoms)]
            checks = {}
            for mask in range(1,1 << len(names)):
                if all((mask & d).bit_count() % 2 == 0 for d in shifts) and insert(checks,mask):
                    equations.append((sum(1 << (names[j]-1) for j in active_bits(mask)),0))
        dim,masks = affine_space(source.names,equations)
        return dim,{i+1:f ^ ((word >> i) & 1) for i,f in enumerate(masks)}

    def orbit_word(self):
        base = self.first_core_word()
        if base is None:
            return None
        _,forms = self.translation_forms(base)
        result = round_chart(self.exterior,forms)
        return self._checked(result,result.word)

    def _checked(self, result, word):
        if literal_loss(self.core,word) or literal_loss(self.rows,word) != result.loss:
            raise AssertionError("the original named completion changed the certified loss")
        return ScoredWord(word,result.loss,result.mean_eighths,result.rank,
                          result.support,result.isolated,result.gain_eighths)


def named_cut_splits(rows):
    """Cuts by received name threshold, plus the invariant multiplicity-four scope split."""
    scopes = Counter(tuple(sorted(map(abs,row))) for row in rows)
    core = [i for i,row in enumerate(rows) if scopes[tuple(sorted(map(abs,row)))] == 4]
    if 0 < len(core) < len(rows) and len(core) % 4 == 0:
        yield set(core)
    maxima = [max(map(abs,row)) for row in rows]
    for cut in sorted(set(maxima))[:-1]:
        core = {i for i,m in enumerate(maxima) if m > cut}
        if len(core) >= 16 and len(core)%4 == 0:
            yield core


def original_passer(rows):
    """Try the input-derived splits, returning only a strictly passing complete word."""
    rows = tuple(map(tuple,rows))
    if not rows or any(len(row) != 3 or any(type(x) is not int or not x for x in row)
                       or len({abs(x) for x in row}) != 3 for row in rows):
        raise ValueError("proper signed ordinary 3-CNF required")
    for indices in named_cut_splits(rows):
        try:
            chart = CarryExterior([row for i,row in enumerate(rows) if i in indices],
                                  [row for i,row in enumerate(rows) if i not in indices])
        except ValueError:
            continue
        for method in (chart.transparent_word,chart.orbit_word):
            result = method()
            if result is not None and 32*result.loss < 3*len(rows):
                return result
    names = sorted({abs(lit) for row in rows for lit in row})
    raw = round_chart(rows,{v:1 << (i+1) for i,v in enumerate(names)})
    return raw if 32*raw.loss < 3*len(rows) else None


def transparent_star(exterior, packet_count):
    """Attach a common free register to every exterior component, preserving its exact optimum."""
    exterior = tuple(map(tuple,exterior))
    used = sorted({abs(lit) for row in exterior for lit in row})
    if not used or type(packet_count) is not int or packet_count <= 0:
        raise ValueError("a nonempty exterior and a positive packet count are required")
    parent = {v:v for v in used}
    def root(v):
        while v != parent[v]:
            parent[v] = parent[parent[v]]
            v = parent[v]
        return v
    for row in exterior:
        for x in row[1:]:
            parent[root(abs(x))] = root(abs(row[0]))
    anchors = sorted({root(v) for v in used})
    if len(anchors) > packet_count:
        raise ValueError("one connecting packet is needed per exterior component")
    first = set(anchors)
    terminals = anchors+[v for v in used if v not in first]
    last = max(used)
    def fresh():
        nonlocal last
        last += 1
        return last
    regs = [(fresh(),fresh())]
    for i in range(packet_count):
        regs.append((terminals[i] if i < len(terminals) else fresh(),fresh()))
        regs.append((fresh(),fresh()))
    rows = []
    for i in range(packet_count):
        (_,packet),last = signed_packet(regs,(0,2*i+1,2*i+2),(DIGITS,)*3,last)
        rows.extend(packet)
    return tuple(rows)


def gap_print(exterior, ratio):
    """Print exact rational t/g by repeating original clauses with their multiplicities."""
    if ratio <= 3:
        raise ValueError("the strict density transfer uses a fixed rational greater than three")
    exterior = tuple(map(tuple,exterior))
    a,b = ratio.as_integer_ratio()
    core = transparent_star(exterior,b*len(exterior))
    return core,exterior*(16*a)
