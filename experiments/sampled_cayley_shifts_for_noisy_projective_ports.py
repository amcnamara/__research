"""Deterministic signed-shift seeds and checkable local and exact residual bounds on real port words."""

from dataclasses import dataclass
from fractions import Fraction as Q
from functools import cache
from itertools import product

from collinear_ports_in_projective_quartet_assemblies import MarkedLineTransfer
from consistent_xor_expander_cut import recover_gauge
from cyclic_quotient_descent import divide, mul
from decoding_mutually_dependent_projective_port_blocks import ProjectivePortSource
from dual_channel_decoding_for_an_affine_bank_of_ors import walsh
from logarithmic_errors_in_xor_cut import rounded_cut
from projective_line_native_profiles import recognize_quartets
from relative_quotient_padding import irreducible
from sampling_signed_projective_line_quartets import COLD, majority_line_section
from winding_at_signed_five_row_junctions import floor_log2


@cache
def expanding_shifts(order):
    """Use exact conditional expectations and check the half-gap on every nontrivial character."""
    if order<4 or order&(order-1):
        raise ValueError("expected a binary point group of order at least four")
    weights = [0]+[1]*(order-1)
    sums = [0]*order
    selected = []
    while not selected or 2*max(sums[1:])>len(selected):
        profile = walsh(weights)
        h = min(range(1,order),key=profile.__getitem__)
        selected.append(h)
        for a in range(1,order):
            if (a&h).bit_count()%2:
                sums[a] -= 1
            else:
                weights[a] *= 4
                sums[a] += 1
    assert len(selected)<=8*(order.bit_length()-1)
    return tuple(selected)


def nonbasis(shifts):
    seen = {0}
    extras = []
    for h in dict.fromkeys(shifts):
        if h in seen:
            extras.append(h)
        else:
            seen |= {x^h for x in seen}
    return tuple(extras)


def signed_edges(g,signs,shifts,guessed):
    edges = []
    for h in shifts:
        for a in range(g.order):
            b = a^h
            if a<b:
                bit = (signs>>g.line_index(a,h)&1) if a else 0
                edges.append((a,b,bit ^ guessed.get(h,0)))
    return edges


def synchronized_words(g,signs):
    shifts = expanding_shifts(g.order)
    modulus = irreducible(g.order.bit_length()-1)
    for scale in range(1,g.order):
        moved = [divide(mul(h,scale),modulus)[1] for h in shifts]
        extra = nonbasis(moved)
        for bits in product((0,1),repeat=len(extra)):
            edges = signed_edges(g,signs,moved,dict(zip(extra,bits)))
            try:
                gauge = recover_gauge(g.order,edges)
            except ValueError:
                gauge = rounded_cut(g.order,edges)
            word = sum(b << (a-1) for a,b in enumerate(gauge) if a)
            yield word
            yield word ^ ((1<<g.points)-1)


@dataclass(frozen=True)
class PortWitness:
    word: int
    loss: int
    lower: int
    residual: tuple
    exact: bool


class GlobalPortDecoder:
    def __init__(self, geometry,signs):
        if type(signs) is not int or not 0<=signs<1<<len(geometry.lines):
            raise ValueError("expected one Boolean sign per line")
        self.g,self.signs = geometry,signs

    @classmethod
    def from_quartets(cls, rows):
        g,_,signs = recognize_quartets(rows)
        return cls(g,signs)

    def loss(self,word):
        return (self.g.syndrome(word)^self.signs).bit_count()

    def descend(self, word):
        syn = self.g.syndrome(word)^self.signs
        degree = self.g.order//2-1
        while True:
            counts = [(syn&star).bit_count() for star in self.g.stars]
            site = max(range(1,self.g.order),key=counts.__getitem__)
            if 2*counts[site]<=degree:
                return word
            syn ^= self.g.stars[site]
            word ^= 1 << (site-1)

    def certificate(self, word, *, enumerate_residual=True):
        g = self.g
        syn = g.syndrome(word)^self.signs
        loss = syn.bit_count()
        margins = [g.order//2-1-2*(s&syn).bit_count() for s in g.stars]
        if min(margins[1:])<0:
            raise ValueError("the certificate requires a single-point local minimum")
        radius = 12*loss//g.order
        residual = tuple(sorted((a for a in range(1,g.order) if margins[a]<=2*(radius-1)),
                                key=lambda a:(margins[a],a)))
        r = min(radius,len(residual))
        lower = loss
        margin_sum = 0
        prefix,prefix_syn,best_prefix,best_loss = word,syn,word,loss
        for t,a in enumerate(residual[:r],1):
            margin_sum += margins[a]
            lower = min(lower,loss+margin_sum-t*(t-1))
            prefix ^= 1 << (a-1)
            prefix_syn ^= g.stars[a]
            prefix_loss = prefix_syn.bit_count()
            if prefix_loss<best_loss:
                best_prefix,best_loss = prefix,prefix_loss
        lower = max(0,lower)
        if best_loss==lower:
            return PortWitness(best_prefix,best_loss,lower,residual,True)
        if enumerate_residual and len(residual)<=2*(g.order.bit_length()-1):
            best_word,best = word,loss
            test,s = word,syn
            for j in range(1,1<<len(residual)):
                a = residual[(j&-j).bit_length()-1]
                test ^= 1 << (a-1)
                s ^= g.stars[a]
                score = s.bit_count()
                if score<best:
                    best_word,best = test,score
            return PortWitness(best_word,best,best,residual,True)
        return PortWitness(word,loss,lower,residual,False)

    def solve(self):
        center,_ = majority_line_section(self.g,self.signs)
        best = self.certificate(self.descend(center if center is not None else 0))
        if best.exact:
            return best
        for seed in synchronized_words(self.g,self.signs):
            trial = self.certificate(self.descend(seed))
            if trial.exact:
                return trial
            if trial.loss<best.loss:
                best = trial
        return best


class GlobalJoinedWitness:
    def __init__(self, source):
        self.source = source
        self.decoder = GlobalPortDecoder(source.geometry,source.signs)
        self.certificate = self.decoder.solve()

    @classmethod
    def from_printed(cls,printed):
        return cls(ProjectivePortSource.from_printed(printed))

    def full_word(self):
        return self.source.complete_at_ports(self.certificate.word)

    def normalized_mean_interval(self,t=COLD):
        transfer = MarkedLineTransfer(4,self.source.decorated,t)
        l = len(self.source.geometry.lines)
        if transfer.ratio==1:
            value = transfer.mean[0]/transfer.physical_rows
            return value,value
        # All additive orbits have the same multiplicity in the port partition.
        p = self.source.geometry.points - (self.source.geometry.order.bit_length()-1)
        bits = floor_log2(1/transfer.ratio)
        entropy = Q(p,bits) if bits else Q(p)/(1-transfer.ratio)
        low = Q(self.certificate.lower,l)
        high = min(Q(1),(self.certificate.loss+entropy)/l)
        return tuple(sorted((transfer.normalized_mean(low),transfer.normalized_mean(high))))
