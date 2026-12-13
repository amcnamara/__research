"""Combine binary contractions with transposed field anchors and a simultaneous score."""

from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import product

from decode_affine_prism_by_all_incident_lines import (
    AffineDecoder, read_bit, soft_thresholds,
)
from deterministic_tensor_lists_for_affine_prism_votes import (
    BinaryLists, anchor_count, enumerate_anchors,
)
from majority_on_uniform_reached_regular_syndromes import Evaluation


def inverse(rows,length):
    """An XOR expression for each raw coefficient in terms of the encoded axis."""
    pivots = {}
    for i,x in enumerate(rows):
        mask = 1<<i
        while x:
            j = x.bit_length()-1
            if j not in pivots:
                pivots[j] = x,mask
                break
            v,w = pivots[j]
            x ^= v
            mask ^= w
        if len(pivots)==length:
            break
    if len(pivots)!=length:
        raise ValueError("incomplete axis")
    for j in range(length):
        word,bits = 1<<j,0
        while word:
            v,m = pivots[word.bit_length()-1]
            word ^= v
            bits ^= m
        yield tuple(i for i in range(len(rows)) if bits>>i&1)


def project(v,h):
    return tuple((x&h).bit_count()%2 for x in v)


def combine(weights,rows,mul):
    answer = [0]*len(rows[0])
    for r,w in zip(rows,weights,strict=True):
        if w:
            for i,x in enumerate(r):
                answer[i] ^= mul(x,w)
    return tuple(answer)


class FieldAnchors:
    """The field-valued last axis is not expanded into independent guesses."""

    def __init__(self, affine, binary, forms, length, required):
        self.affine = affine
        self.field = affine.field
        self.width = affine.width
        self.binary = binary
        self.length = length
        self.need = required
        self.q = q = affine.field.q
        if not length<=required<=q or len(forms)!=binary.base.width:
            raise ValueError("need enough full field positions")
        if affine.outer.width!=binary.width*q:
            raise ValueError("wrong tensor axes")
        self.left = tuple(inverse(forms,length))
        self.log = Counter()

    @classmethod
    def printed(cls,q,length,order,slots):
        if order<2 or 64*max(length,slots)>q:
            raise ValueError("use the full affine parameters")
        a = AffineDecoder.printed(q,length,order,slots)
        binary = BinaryLists(Evaluation(q,a.field.modulus,length),order-1)
        forms = [a.field.form(x,h,length) for x,h in product(range(q),repeat=2)]
        return cls(a,binary,forms,length,q//32)

    @property
    def guarantee(self):
        return (1-F(self.need,self.q))*2*self.binary.radius

    def encode(self,table):
        return self.affine.encode(table)

    def lists(self,row):
        """Try a binary word per basis form and require every projected word to be listed."""
        q = self.q
        choices = []
        counts = []
        for z in range(q):
            column = row[z::q]
            bins = [set(self.binary.errors_and_erasures(tuple(
                None if b is None else (h&b).bit_count()%2 for b in column))) for h in range(q)]
            counts.append(sum(map(len,bins)))
            out = []
            for ws in product(*(bins[1<<j] for j in range(q.bit_length()-1))):
                v = tuple(sum(b<<j for j,b in enumerate(bits)) for bits in zip(*ws))
                if all(project(v,h) in bins[h] for h in range(q)):
                    out.append(v)
            choices.append(tuple(sorted(out)))
        return choices,sum(counts)

    @lru_cache(maxsize=4096)
    def rows(self,v):
        # Undo only the first binary axis. Entries can already be field values.
        width = len(v)//self.binary.base.width
        out = []
        for indices in self.left:
            coeff = [0]*width
            for i in indices:
                for j in range(width):
                    coeff[j] ^= v[i*width+j]
            out.append(tuple(coeff))
        return tuple(out)

    @lru_cache(maxsize=8192)
    def evaluate(self,v,z):
        return combine(self.field.powers(z,self.length),self.rows(v),self.field.mul)

    def supports(self,z,v,w,anchor):
        # A projected binary candidate contracts against a FIELD argument.
        # Apply its form on the other axis of the anchor before comparing.
        for h in range(self.q):
            form = self.field.form(z,h,self.length)
            u = combine([(form>>j)&1 for j in range(self.length)],
                        self.rows(anchor),self.field.mul)
            if self.evaluate(project(v,h),w)!=u:
                return False
        return True

    def interpolate(self,chosen):
        """Recover the last polynomial at each encoded binary position."""
        f = self.field
        items = sorted(chosen.items())[:self.length]
        out = []
        for z in range(self.q):
            weights = []
            for x,_ in items:
                u,v = 1,1
                for y,_ in items:
                    if y!=x:
                        u,v = f.mul(u,z^y),f.mul(v,x^y)
                weights.append(next(t for t in range(self.q) if f.mul(v,t)==u))
            out.append(combine(weights,[v for _,v in items],f.mul))
            if z in chosen and chosen[z]!=out[-1]:
                return None
        return tuple(b for coord in zip(*out) for b in coord)

    def proposals(self,row):
        lists,num = self.lists(row)
        self.log["full candidates"] += sum(map(len,lists))
        depth = anchor_count(2*num,self.length-1,self.need,
                             self.q*(self.need-self.length+1),self.length)
        seen = set()
        for anchors in enumerate_anchors(lists,depth):
            self.log["branches"] += 1
            left = [tuple(v for v in vs if all(self.supports(z,v,w,u) for w,u in anchors))
                    for z,vs in enumerate(lists)]
            if sum(bool(vs) for vs in left)<self.need:
                continue
            hits = {}
            for z,vs in enumerate(left):
                for v in vs:
                    score = sum(any(self.evaluate(v,w)==self.evaluate(u,z) for u in us)
                                for w,us in enumerate(left))
                    if score>=self.need:
                        hits.setdefault(z,[]).append(v)
            if len(hits)<self.need or any(len(vs)!=1 for vs in hits.values()):
                continue
            table = self.interpolate({z:vs[0] for z,vs in hits.items()})
            if table is not None and table not in seen:
                seen.add(table)
                self.log["interpolated"] += 1
                yield table

    def candidates(self,received,hard=False):
        if hard:
            raise ValueError("the field reader uses soft scores")
        guesses = self.affine.incident(received)
        for row in soft_thresholds(guesses):
            yield from self.proposals(row)

    def recover(self,layout,syndrome):
        return read_bit(layout,syndrome,self)
