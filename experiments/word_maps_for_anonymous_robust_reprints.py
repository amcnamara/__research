"""Two-way assignment maps for the actual signed anonymous side-thirteen CNF."""

from array import array
from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from itertools import product

from decoding_signed_nae_on_triangulated_surfaces import affine_solve
from recover_old_clauses_from_robust_reprints import block_structure, decode_scopes


# Numbers of minimum private assignments for zero through three true raw literals.
MINIMUM_COUNTS = {19: (162, 36, 96, 208), 25: (270, 72, 192, 512)}


def optimum_private_probability(parity_rows, wrong, rows_per_block, unread):
    """Exact one-shot probability of attaining the supplied loss with unread private signs."""
    if not 0 <= wrong <= parity_rows or not 0 <= unread <= 4*parity_rows:
        raise ValueError("invalid parity inventory or unread-block budget")
    counts = MINIMUM_COUNTS[rows_per_block]
    dimension = 10 if rows_per_block == 19 else 13
    multiplicities = (wrong, 3*(parity_rows-wrong), 3*wrong, parity_rows-wrong)
    numerator = 1
    remaining = unread
    for count, copies in sorted(zip(counts, multiplicities), reverse=True):
        take = min(copies, remaining)
        numerator *= count**take
        remaining -= take
    return Fraction(numerator, 1 << (dimension*unread))


def signed_buffer(rows):
    data = array('q')
    largest = 0
    for clause in rows:
        a, b, c = clause
        if not a or not b or not c or len({abs(a),abs(b),abs(c)}) != 3:
            raise ValueError("expected a proper nonzero microscopic row")
        largest = max(largest,abs(a),abs(b),abs(c))
        if largest.bit_length() > 63 and isinstance(data,array):
            data = list(data)
        data.extend((a,b,c))
    if not data:
        raise ValueError("empty print")
    external = None
    if largest > len(data):
        external = [0]+sorted({abs(x) for x in data})
        indices = {v:i for i,v in enumerate(external)}
        data = array('q', (indices[abs(v)]*(1 if v>0 else -1) for v in data))
        largest = len(external)-1
    return data, largest, external


@cache
def private_masks(width):
    size = 1 << width
    all_words = (1 << size)-1
    positive = [sum(1 << x for x in range(size) if x & (1<<i)) for i in range(width)]
    return all_words, [(m, all_words^m) for m in positive]


class ReceivedBlocks:
    def __init__(self, rows):
        self.data, self.largest, self.external = signed_buffer(rows)
        unsigned = array('Q',map(abs,self.data))
        (self.scopes, self.printed_rows, self.block_size, self.anchor,
         representatives, contacts) = block_structure(unsigned,self.largest,retain_blocks=True)
        self.block_rows = {r:[] for r in contacts}
        self.private = defaultdict(list)
        for v, r in enumerate(representatives):
            if r >= 0:
                self.private[r].append(v)
        self.present = sorted(set(unsigned))
        del unsigned
        corners = Counter()
        for idx in range(0,len(self.data),3):
            row = self.data[idx:idx+3]
            r = next(representatives[abs(x)] for x in row if representatives[abs(x)] >= 0)
            self.block_rows[r].append(idx)
            for x in row:
                if x < 0 and abs(x) in contacts[r]:
                    corners[r] |= 1 << contacts[r].index(-x)
        by_scope = defaultdict(set)
        self.forbidden = {}
        for r, sites in contacts.items():
            signed = {v: (corners[r] >> j)&1 for j,v in enumerate(sites)}
            key = tuple(sorted(sites))
            by_scope[key].add(sum(signed[v] << j for j,v in enumerate(key)))
            self.forbidden[r] = tuple(-v if bit else v for v,bit in signed.items())
        self.charges = {}
        for key, forbidden in by_scope.items():
            parity = {c.bit_count()%2 for c in forbidden}
            if len(forbidden) != 4 or len(parity) != 1:
                raise ValueError("raw blocks must give all four corners of one parity")
            self.charges[key] = 1^parity.pop()

    def name(self,v):
        return v if self.external is None else self.external[v]

    def _best_private_bits(self, sites, rows, values):
        ids = {v:i for i,v in enumerate(sites)}
        all_words, masks = private_masks(len(sites))
        zero = one = all_words
        for row in rows:
            sat = 0
            for x in row:
                v = abs(x)
                if v in ids:
                    sat |= masks[ids[v]][x<0]
                elif values[v] ^ (x<0):
                    sat = all_words
                    break
            one = (one & sat) | zero
            zero &= sat
        allowed = zero or one
        if not allowed:
            raise ValueError("no private word with its native block minimum")
        return (allowed & -allowed).bit_length()-1

    def original_signs(self, row_ids):
        """A full block query returns a 3-bit negative-literal mask per received row."""
        return [sum(int(x<0)<<j for j,x in enumerate(self.data[3*i:3*i+3])) for i in row_ids]

    def complete(self, raw, anchor, *, unread=0, read_signs=None, rng=None):
        if anchor not in (0,1):
            raise ValueError("expected a Boolean physical anchor")
        if not 0 <= unread <= len(self.block_rows) or (unread and rng is None):
            raise ValueError("expected a valid unread-block budget and randomness for blind fills")
        values = bytearray(self.largest+1)
        values[self.anchor] = anchor
        for v, bit in raw.items():
            values[v] = bit
        blind = set()
        if unread:
            counts = MINIMUM_COUNTS[self.block_size]
            def minimum_count(root):
                return counts[sum(raw[abs(x)]^(x<0) for x in self.forbidden[root])]
            blind.update(sorted(self.block_rows, key=minimum_count, reverse=True)[:unread])
        for root, offsets in self.block_rows.items():
            sites = self.private[root]
            if root in blind:
                chosen = rng.getrandbits(len(sites))
            elif read_signs is None:
                chosen = self._best_private_bits(sites,(self.data[i:i+3] for i in offsets),values)
            else:
                signs = read_signs(tuple(i//3 for i in offsets))
                rows = [tuple(-abs(x) if mask & (1<<j) else abs(x)
                              for j,x in enumerate(self.data[i:i+3]))
                        for i,mask in zip(offsets,signs,strict=True)]
                chosen = self._best_private_bits(sites,rows,values)
            for j,v in enumerate(sites):
                values[v] = (chosen>>j)&1
        return {self.name(v):values[v] for v in self.present}

    def loss(self,word):
        it = iter(self.data)
        return sum(not any(word[self.name(abs(x))] ^ (x<0) for x in row)
                   for row in zip(it,it,it,strict=True))


def actual_hubs(neighbors):
    hubs = []
    covered = set()
    for u, adj in neighbors.items():
        if len(adj) != 48 or u in covered:
            continue
        counts = Counter(w for v in adj for w in neighbors[v])
        sites = {u} | adj | {v for v,k in counts.items() if k >= 9}
        if len(sites) != 78:
            raise ValueError("inconsistent hub membership")
        twins = defaultdict(list)
        for v in sites:
            twins[tuple(sorted(neighbors[v] & sites))].append(v)
            if len(neighbors[v]) == 48:
                covered.add(v)
        pairs = tuple(tuple(sorted(t)) for t in twins.values())
        if len(pairs) != 39 or any(len(t) != 2 for t in pairs):
            raise ValueError("inconsistent hub twins")
        hubs.append(pairs)
    return hubs


class AnonymousRawMaps:
    def __init__(self, scopes, charges, printed_rows, block_size):
        self.source, geo = decode_scopes(scopes,printed_rows,block_size,retain_geometry=True)
        self.geometry, self.charges = geo, charges
        self.input_names = {abs(x) for c in self.source.clauses for x in c}
        self.hubs = defaultdict(list)
        for pairs in actual_hubs(geo.clean_neighbors):
            self.hubs[geo.wire_at[pairs[0][0]]].append(pairs)
        crossing = set(geo.crossing)
        gates = defaultdict(lambda:defaultdict(list))
        by_wire, by_module = defaultdict(list), defaultdict(list)
        for row in scopes:
            if row in crossing:
                mods = tuple(sorted(geo.module_at[v] for v in row))
                gates[geo.gate_at[mods[0]]][mods].append(row)
            else:
                by_wire[geo.wire_at[row[0]]].append(row)
                mods = {geo.module_at.get(v) for v in row}
                if len(mods) == 1 and None not in mods:
                    by_module[mods.pop()].append(row)
        self.quartets = {g:tuple(sorted(groups.items())) for g,groups in gates.items()}
        self.base, self.toggle = {}, {}
        for w, rows in by_wire.items():
            sites = sorted({v for row in rows for v in row})
            ids = {v:i for i,v in enumerate(sites)}
            equations = [(sum(1<<ids[v] for v in row),charges[row]) for row in rows]
            b,_ = affine_solve(equations)
            t0,t1 = self.hubs[w][0][0]
            template = [(m,0) for m,_ in equations]+[((1<<ids[t0])|(1<<ids[t1]),1)]
            t,_ = affine_solve(template)
            for v,i in ids.items():
                self.base[v] = (b>>i)&1
                self.toggle[v] = (t>>i)&1

        active = {v for row in crossing for v in row}
        self.high = {}
        for m,rows in by_module.items():
            sites = sorted({v for row in rows for v in row})
            ids = {v:i for i,v in enumerate(sites)}
            eqs = [(sum(1<<ids[v] for v in row),0) for row in rows]
            for v,i in ids.items():
                if v in active or len(geo.clean_neighbors[v]) == 64:
                    eqs.append((1<<i,int(v in active)))
            bits,_ = affine_solve(eqs)
            self.high[m] = tuple(v for v,i in ids.items() if bits>>i & 1)
        self.phase = self._calibrate()

    def _orientations(self,g,read):
        flags = 0
        for j,(_,rows) in enumerate(self.quartets[g]):
            errors = sum(self.charges[row]^read(row[0])^read(row[1])^read(row[2]) for row in rows)
            if len(rows) != 4 or errors not in (1,3):
                raise ValueError("the four signed gate equations must have one or three errors")
            flags |= (errors==3)<<j
        return flags

    def _calibrate(self):
        geo = self.geometry
        phase = {geo.reference:0}
        unary = []
        tables = {}
        def record(w,value):
            if phase.setdefault(w,value) != value:
                raise ValueError("inconsistent wire calibration")
        for g,(x,y,z) in geo.gates.items():
            table = {}
            names = sorted({x,y,z}-{geo.reference})
            for bits in product((0,1),repeat=len(names)):
                s = dict(zip(names,bits))
                s[geo.reference] = 0
                def read(v):
                    return self.base[v] ^ (self.toggle[v] & s[geo.wire_at[v]])
                table[s[x],s[y],s[z]] = self._orientations(g,read).bit_count()%2
            tables[g] = table
            at_zero = table[0,0,0]
            if x == y:
                unary.append((x,z,1^at_zero))
            else:
                gx, gy = table[0,1,0]^at_zero, table[1,0,0]^at_zero
                record(x,gx)
                record(y,gy)
                record(z,at_zero^(gx & gy))
        for x,z,delta in unary:
            record(x,phase[z]^delta)
        for g,table in tables.items():
            x,y,z = geo.gates[g]
            for (a,b,c), bad in table.items():
                expected = c^phase[z]^int(x==y)^((a^phase[x]) & (b^phase[y]))
                if expected != bad:
                    raise ValueError("invalid signed gate table")
        return phase

    def old_loss(self,word):
        return sum(not any(word[abs(x)] ^ (x<0) for x in c) for c in self.source.clauses)

    def raw_loss(self,word):
        return sum(rhs^word[a]^word[b]^word[c] for (a,b,c),rhs in self.charges.items())

    def encode(self,word):
        geo = self.geometry
        values = {v:word[v] for v in self.input_names}
        if any(b not in (0,1) for b in values.values()):
            raise ValueError("expected Boolean old word")
        values[geo.reference] = 0
        for z,(x,y) in geo.definitions.items():
            if x == y:
                values[z] = 1^values[x]
        for z,(x,y) in geo.definitions.items():
            if x != y:
                values[z] = values[x]&values[y]
        relative = {w:bit^self.phase[w] for w,bit in values.items()}
        raw = {v:b^(self.toggle[v] & relative[geo.wire_at[v]]) for v,b in self.base.items()}
        for g,groups in self.quartets.items():
            flags = self._orientations(g,raw.__getitem__)
            change = flags ^ (flags.bit_count()%2)
            if not change:
                continue
            incidence = defaultdict(int)
            for j,(mods,_) in enumerate(groups):
                for m in mods:
                    incidence[m] |= 1<<j
            # The six columns are the six edges of K4. An even vector is a sum of disjoint pairs.
            labels = {c:m for m,c in incidence.items()}
            while change:
                p = change & -change
                change ^= p
                q = change & -change
                change ^= q
                for v in self.high[labels[p|q]]:
                    raw[v] ^= 1
        return raw

    def round_candidates(self,word):
        ref = self.geometry.reference
        votes = {}
        for w,hubs in self.hubs.items():
            zero = one = 0
            for pairs in hubs:
                bits = {word[u]^word[v]^self.base[u]^self.base[v]^self.phase[w] for u,v in pairs}
                if len(bits) == 1:
                    if bits.pop():
                        one += 1
                    else:
                        zero += 1
            votes[w] = (zero,one)
        candidates = []
        for common in (0,1):
            decoded = {w:int(counts[1^common]>counts[common]) for w,counts in votes.items()}
            candidates.append({v:decoded[v]^decoded[ref] for v in self.input_names})
        return candidates

    def round(self,word):
        return min(self.round_candidates(word),key=self.old_loss)


class AnonymousWordMaps:
    def __init__(self,clauses):
        self.blocks = ReceivedBlocks(clauses)
        b = self.blocks
        self.raw = AnonymousRawMaps(b.scopes,b.charges,b.printed_rows,b.block_size)
        self.source = self.raw.source

    def encode(self,old_word,anchor=0, *, unread=0, read_signs=None, rng=None):
        """With a block oracle, private input signs may be erased before construction."""
        return self.blocks.complete(self.raw.encode(old_word),anchor,unread=unread,
                                    read_signs=read_signs,rng=rng)

    def round(self,physical_word):
        values = {v:physical_word[self.blocks.name(v)] for v in self.raw.base}
        return self.raw.round(values)
