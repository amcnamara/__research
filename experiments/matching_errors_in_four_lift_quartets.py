"""Recover hidden matching errors from complete four-row lifts using only received signed triples."""

from array import array
from collections import defaultdict
from random import Random

from affine_product_side_search import solve_rows


class TwinDifferences:
    def __init__(self, size):
        self.parents = list(range(size))
        self.sizes = [1]*size
        self.offsets = [0]*size

    def find(self, i):
        root = i
        parity = 0
        while self.parents[root] != root:
            parity ^= self.offsets[root]
            root = self.parents[root]
        start_offset = parity
        while i != root:
            following, delta = self.parents[i], self.offsets[i]
            self.parents[i], self.offsets[i] = root, parity
            i = following
            parity ^= delta
        return root,start_offset

    def relate(self, i, j, value):
        a,x = self.find(i)
        b,y = self.find(j)
        if a == b:
            if x^y != value:
                raise ValueError("clean quartets have incompatible twin differences")
            return
        if self.sizes[a] > self.sizes[b]:
            a,b = b,a
        self.parents[a] = b
        self.offsets[a] = x^y^value
        self.sizes[b] += self.sizes[a]


class ReceivedFourLift:
    def __init__(self, rows, fibers=None):
        self.names = []
        slots = {}
        neighbors = []
        bits = []
        self.letters = array("Q")
        for row in rows:
            if len(row) != 3 or any(type(lit) is not int or not lit for lit in row):
                raise ValueError("expected signed ternary clauses with nonzero integer names")
            sites = []
            for lit in row:
                name = abs(lit)
                i = slots.get(name)
                if i is None:
                    i = len(self.names)
                    slots[name] = i
                    self.names.append(name)
                    neighbors.append(0)
                    bits.append(1<<i)
                self.letters.append(2*i+int(lit<0))
                sites.append(i)
            a,b,c = sites
            if a == b or a == c or b == c:
                raise ValueError("a clause repeats a site")
            neighbors[a] |= bits[b] | bits[c]
            neighbors[b] |= bits[a] | bits[c]
            neighbors[c] |= bits[a] | bits[b]
        if not self.names:
            raise ValueError("the received source is empty")
        self.size = len(self.letters)//3
        if fibers is None:
            twin_classes = defaultdict(list)
            for i,adjacent in enumerate(neighbors):
                twin_classes[adjacent].append(i)
            pairs = list(twin_classes.values())
        else:
            pairs = [[slots[v] for v in pair] for pair in fibers]
        if (any(len(p)!=2 for p in pairs) or
                sorted(i for p in pairs for i in p) != list(range(len(self.names)))):
            raise ValueError("two-site fibers were not recovered from the received neighborhoods")
        self.fibers = [tuple(self.names[i] for i in pair) for pair in pairs]
        local = [None]*len(slots)
        for f,pair in enumerate(pairs):
            for side,i in enumerate(pair):
                local[i] = f,side
        self.groups = {}
        self.present = bytearray()
        self.rhs = bytearray()
        self.group_ids = array("Q")
        self.patterns = bytearray()
        for start in range(0,len(self.letters),3):
            a,b,c = self.letters[start:start+3]
            cells = sorted((local[a>>1],local[b>>1],local[c>>1]))
            key = tuple(f for f,_ in cells)
            if key[0] == key[1] or key[1] == key[2]:
                raise ValueError("a projected clause repeats a fiber")
            pat = sum(v<<j for j,(_,v) in enumerate(cells))
            g = self.groups.get(key)
            if g is None:
                g = len(self.present)
                self.groups[key] = g
                self.present.append(0)
                self.rhs.append(0)
            if self.present[g] & (1<<pat):
                raise ValueError("duplicate row in a projected triple")
            self.present[g] |= 1<<pat
            self.rhs[g] |= (1^((a^b^c)&1)) << pat
            self.group_ids.append(g)
            self.patterns.append(pat)
        if any(v not in (0x69,0x96) for v in self.present):
            raise ValueError("a projected triple does not contain exactly four parity lifts")

    def corrected_errors(self):
        """Return received row indices of the unique errors under the one-error-per-quartet promise."""
        differences = TwinDifferences(len(self.fibers))
        bad = []
        for key,g in self.groups.items():
            word = self.rhs[g]
            if word.bit_count()%2:
                bad.append((key,g))
                continue
            # 000 and 001 provide respective reference rows for even and odd local parity.
            base = int(self.present[g] == 0x96)
            for j in (1,2):
                other = base^1^(1<<j)
                differences.relate(key[0],key[j],((word>>base)^(word>>other))&1)
        mistakes = {}
        for key,g in bad:
            offsets = [differences.find(i) for i in key]
            if len({root for root,_ in offsets}) != 1:
                raise ValueError("an odd quartet crosses clean difference components")
            changes = sum(value<<j for j,(_,value) in enumerate(offsets))
            patterns = [i for i in range(8) if self.present[g] & (1<<i)]
            aligned = [((self.rhs[g]>>i)^(changes&i).bit_count()) & 1 for i in patterns]
            majority = int(sum(aligned)>2)
            failures = [i for i,v in zip(patterns,aligned) if v != majority]
            if len(failures) != 1:
                raise ArithmeticError("an odd quartet must have a unique minority")
            mistakes[g] = failures[0]
        return tuple(i for i,(g,p) in enumerate(zip(self.group_ids,self.patterns))
                     if mistakes.get(g) == p)

    def _equation(self, i, errors, bits):
        a,b,c = self.letters[3*i:3*i+3]
        return bits[a>>1]|bits[b>>1]|bits[c>>1], 1^((a^b^c)&1)^(i in errors)

    def evaluate(self, word):
        """Return the original ordinary loss and the set of failed odd parity equations."""
        value = [(word >> i)&1 for i in range(len(self.names))]
        ordinary = 0
        parity = []
        for start in range(0,len(self.letters),3):
            a,b,c = self.letters[start:start+3]
            trues = (value[a>>1]^(a&1))+(value[b>>1]^(b&1))+(value[c>>1]^(c&1))
            ordinary += trues == 0
            if trues%2 == 0:
                parity.append(start//3)
        return ordinary,tuple(parity)

    def witness(self, errors):
        """Solve the corrected parity system, score its small fibers, and return a verified word."""
        errors = frozenset(errors)
        dimensions = len(self.names)
        bits = [1<<i for i in range(dimensions)]
        pilot = Random(19217).sample(range(self.size),min(self.size,6*dimensions))
        for selected in (pilot,range(self.size)):
            sol = solve_rows((self._equation(i,errors,bits) for i in selected),dimensions)
            if sol is None:
                raise ValueError("the corrected equations are inconsistent")
            origin, basis = sol
            directions = [v for v in basis if v]
            if selected is pilot and len(directions)>2:
                continue
            words = [origin]
            if len(directions)<=2:
                for v in directions:
                    words += [w^v for w in words]
            best = None
            for word in words:
                loss,failed = self.evaluate(word)
                if frozenset(failed)==errors and (best is None or loss<best[0]):
                    best = loss,word
            if best is not None:
                loss,word = best
                return {name:(word>>i)&1 for i,name in enumerate(self.names)},loss
        raise ValueError("the claimed error set has no lift to the received clauses")

    def native_extension(self, named_word, decorated):
        """Return the zero anchor name and every subsequent printed bit in native index order."""
        return native_extension_from_literals(self.names,self.letters,named_word,decorated)


def native_extension_from_literals(names,letters,named_word,decorated):
    """Attain the ordinary loss of a source word on the literal five-row printer."""
    values = [named_word[v] for v in names]
    if any(v not in (0,1) for v in values):
        raise ValueError("the named source assignment must be Boolean")
    packets = []
    for truth in range(8):
        bits = bytearray()
        path = 0
        for i in range(3):
            following = path | (truth>>i & 1)
            bits.extend((following,1,1))
            if decorated:
                bits.append(1-path)
            path = following
        bits.append(0)
        packets.append(bits)
    private = bytearray()
    for start in range(0,len(letters),3):
        a,b,c = letters[start:start+3]
        pattern = ((values[a>>1]^(a&1)) | ((values[b>>1]^(b&1))<<1)
                   | ((values[c>>1]^(c&1))<<2))
        private.extend(packets[pattern])
    return max(names)+1,private
