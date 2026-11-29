"""Attach a square-ordered guard to a full proper SAT gap and retain the one global wire."""

from dataclasses import dataclass
from math import isqrt

from balanced_cuts_of_the_native_matching_guard import NativeBags,square_order
from local_terms_on_guarded_matching_covers import LocalGuardLaw,opposed_literal_word
from physical_gibbs_comparisons_on_signed_matching_sources import guarded_three_contact_source
from reprinting_ordinary_loss_at_binary_rank import proper_rows
from rounding_partly_active_guarded_matchings import GuardInteractions
from sampling_the_full_weighted_guard_cover import recover_cells


def components(rows,n):
    neighbors = [set() for _ in range(n)]
    for row in rows:
        a,b,c = (abs(v)-1 for v in row)
        neighbors[a].update((b,c))
        neighbors[b].add(a)
        neighbors[c].add(a)
    found = set()
    roots = []
    for x in range(n):
        if x in found:
            continue
        roots.append(x+1)
        found.add(x)
        stack = [x]
        while stack:
            for u in neighbors[stack.pop()]-found:
                found.add(u)
                stack.append(u)
    return tuple(roots)


@dataclass(frozen=True)
class PaddedGuard:
    base: tuple
    names: tuple
    roots: tuple
    copies: int
    gadget: tuple
    start: int
    rows: tuple
    variables: int
    side: int

    @property
    def gadget_variables(self):
        return 6*self.side**2

    def emit_cell(self,site, cells):
        n = self.variables
        if site < 3*n:
            v = site//3-len(self.names)
            return cells.variables[v] if 0<=v<self.gadget_variables else None
        h = (site-3*n)//15-self.start
        return cells.clauses[h] if 0<=h<len(self.gadget) else None

    def native_bags(self):
        cells = recover_cells(self.gadget,self.gadget_variables)
        law = LocalGuardLaw(self.rows,self.variables)
        return NativeBags.designated(law,cells,lambda v:self.emit_cell(v,cells))

    def extend(self,word):
        if type(word) is not int or not 0<=word<1<<len(self.names):
            raise ValueError("expected one bit for each used old variable")
        gadget_word = opposed_literal_word(self.gadget,self.gadget_variables)
        if gadget_word is None:
            raise ArithmeticError("square guard lost its ordinary satisfying word")
        fresh = len(self.names)+self.gadget_variables
        return word|(gadget_word<<len(self.names))|(((1<<len(self.roots))-1)<<fresh)

    def old_loss(self,word):
        return sum(not any(((word>>(abs(v)-1))&1)==(v>0) for v in row) for row in self.base)


def pad_gap(rows,n=None):
    original,_ = proper_rows(rows,n)
    if not original:
        raise ValueError("the proper gap compiler supplies a nonempty formula")
    names = tuple(sorted({abs(v) for row in original for v in row}))
    number = {name:i+1 for i,name in enumerate(names)}
    base = tuple(tuple((1 if v>0 else -1)*number[abs(v)] for v in row) for row in original)
    roots = components(base,len(names))
    copies = max(64,(1024+len(base)-1)//len(base))
    m = copies*len(base)
    side = isqrt(m//256)
    gadget,ng = square_order(side)
    first_fresh = len(names)+ng+1
    links = tuple((a,b,first_fresh+i) for i,(a,b) in enumerate(zip(roots,roots[1:])))
    shifted = tuple(tuple((1 if v>0 else -1)*(len(names)+abs(v)) for v in row) for row in gadget)
    last = (roots[-1],len(names)+4*side**2+1,first_fresh+len(roots)-1)
    all_rows = tuple(r for r in base for _ in range(copies))+links+shifted+(last,)
    return PaddedGuard(base,names,roots,copies,gadget,m+len(links),all_rows,
                       len(names)+ng+len(roots),side)


def active_registers(factors,word):
    """An explicit complete state attaining the old clause loss, including on a failing word."""
    parent = factors.parent
    n = parent.variables
    if not 0<=word<1<<n:
        raise ValueError("old word outside registered variables")
    bits = [0]+[(word>>i)&1 for i in range(n)]+[1]
    bits += [1-((word>>i)&1) for i in range(n)]
    for row in parent.original:
        values = [((word>>(abs(v)-1))&1)^(v<0) for v in row]
        selected = values.index(1) if 1 in values else 0
        picks = [int(i==selected) for i in range(3)]
        bits += picks+[picks[0]+picks[1]]+[max(0,a-b) for a,b in zip(values,picks,strict=True)]
    raw = sum(1<<(site-1) for value,group in zip(bits,parent.copies,strict=True) if value for site in group)
    choices = []
    for packet in factors.source.packets:
        truths = [((raw>>v)&1)^sign for v,sign in packet]
        choices.append(truths.index(1) if 1 in truths else 0)
    binary = sum(((raw>>v)&1)<<v for v in factors.source.shared)
    return binary,tuple(choices)


def energy(factors,binary,choices):
    if len(choices)!=len(factors.source.packets) or any(a not in (0,1,2) for a in choices):
        raise ValueError("invalid ternary coordinates")
    return (sum(not ((binary>>v)&1) for v in factors.clause_guards)
            +sum(w*(((binary>>v)&1)^sign^(choices[p]==i))
                 for v,p,i,sign,w in factors.interactions()))


def old_majority(factors,binary,n):
    """Read the first n old variables by majority of their occurrence copies."""
    return sum((2*sum((binary>>(v-1))&1 for v in group[1:])>len(group)-1)<<i
               for i,group in enumerate(factors.parent.copies[1:n+1]))


def occupied_prefix_word(width,hash_rows,offset,exists,accept,fallback):
    """All questions use the same hash and a prefix length plus an optional required one bit."""
    if len(hash_rows)!=width+1 or any(not 0<=r<1<<width for r in hash_rows):
        raise ValueError("a (width+1)-row binary affine hash is required")
    if not 0<=offset<1<<len(hash_rows):
        raise ValueError("invalid affine offset")
    # The questions are fixed before any answers. An approximate decision device can
    # answer the entire rectangular list in one round.
    rows = tuple(hash_rows)
    answers = [[exists(rows,offset,k,i) for i in (None,*range(width))]
               for k in range(width+2)]
    for k in range(width+1,-1,-1):
        if answers[k][0]:
            word = sum(int(bool(a))<<i for i,a in enumerate(answers[k][1:]))
            if accept(word) and not any((((rows[j]&word).bit_count()^(offset>>j))&1) for j in range(k)):
                return word
            break
    return fallback


class NativeRecords:
    """Public relation with one binary string per unit of the integer Gibbs weight."""

    def __init__(self,factors,beta=256):
        if type(beta) is not int or beta<0:
            raise ValueError("expected a nonnegative integer inverse temperature")
        self.factors = factors
        self.beta = beta
        self.shared = factors.source.shared
        self.packets = len(factors.source.packets)
        self.word_width = len(self.shared)+2*self.packets
        self.ceiling = len(factors.clause_guards)+sum(w for *_,w in factors.interactions())
        self.width = self.word_width+beta*self.ceiling

    def pack(self,binary,choices,tag=0):
        if type(binary) is not int or binary<0 or binary & ~sum(1<<v for v in self.shared):
            raise ValueError("invalid shared binary word")
        if len(choices)!=self.packets or any(x not in (0,1,2) for x in choices):
            raise ValueError("invalid packet choice")
        if type(tag) is not int or tag<0 or tag.bit_length()>self.beta*self.ceiling:
            raise ValueError("invalid multiplicity tag")
        bits = sum(((binary>>v)&1)<<i for i,v in enumerate(self.shared))
        tern = sum(x<<(2*i) for i,x in enumerate(choices))
        return bits|(tern<<len(self.shared))|(tag<<self.word_width)

    def unpack(self,record):
        binary = sum(((record>>i)&1)<<v for i,v in enumerate(self.shared))
        tern = record>>len(self.shared)
        return binary,tuple((tern>>(2*i))&3 for i in range(self.packets))

    def accepts(self,record):
        if type(record) is not int or record<0 or record.bit_length()>self.width:
            return False
        x,p = self.unpack(record)
        if 3 in p:
            return False
        tag = record>>self.word_width
        return tag.bit_length()<=self.beta*(self.ceiling-energy(self.factors,x,p))


def printed_terms(layout):
    return GuardInteractions(guarded_three_contact_source(layout.rows,layout.variables))
