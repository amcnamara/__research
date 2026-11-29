"""Construct a Boolean word from a named table of products of small Hermitian Paulis."""

from collections import Counter, defaultdict, deque
from fractions import Fraction
from functools import lru_cache

from rounding_named_pauli_clause_measurements import multiply, ordinary_loss, sign_table, symplectic, y_count


@lru_cache(None)
def local_sign_tables(width, initial=None):
    """Generate a finite orbit modulo linear characters. Transposition is a separate generator."""
    if width not in (1,2,3):
        raise ValueError("use local factors of one, two or three qubits")
    axes = range(4**width)
    characters = [sum(((a>>j)&1)<<a for a in axes) for j in range(2*width)]

    def remove_character(word):
        for j,character in enumerate(characters):
            if word>>(1<<j)&1:
                word ^= character
        return word

    changes = []
    for t in axes[1:]:
        swaps = []
        sign = 0
        for a in axes:
            if symplectic(t,a,width):
                sign |= ((1+multiply(t,a,width))//2%2)<<a
                if a<(a^t):
                    swaps.append((1<<a,1<<(a^t)))
        changes.append((swaps,sign))
    changes.append(([],sum((y_count(a,width)%2)<<a for a in axes)))
    start = remove_character(sign_table(width) if initial is None else initial)
    seen = {start}
    pending = deque([start])
    while pending:
        word = pending.popleft()
        for swaps,phase in changes:
            image = word^phase
            for a,b in swaps:
                if bool(word&a)!=bool(word&b):
                    image ^= a|b
            image = remove_character(image)
            if image not in seen:
                seen.add(image)
                pending.append(image)
    return tuple(sorted(seen))


def line_mask(a,b):
    return (1<<a)^(1<<b)^(1<<(a^b))


@lru_cache(None)
def local_mean(width,mask):
    orbit = local_sign_tables(width)
    return Fraction(sum(1-2*((mask&w).bit_count()%2) for w in orbit),len(orbit))


def minimize_wrong_corners(clauses,values,directions):
    """Conditional expectation over one common linear character, after line signs are chosen."""
    frequencies = Counter()
    wrong = 0
    for row in clauses:
        a,b,c = (abs(v) for v in row)
        bits = [values[abs(v)]^(v<0) for v in row]
        if sum(bits)%2:
            continue
        first,second = directions[a],directions[b]
        if not first or not second or first==second or directions[c]!=(first^second):
            raise ValueError("a wrong line needs two independent global directions")
        wrong += 1
        frequencies[first] += 1-2*bits[0]
        frequencies[second] += 1-2*bits[1]
        frequencies[first^second] += 1-2*(bits[0]^bits[1])
    groups = defaultdict(list)
    for mask,coefficient in frequencies.items():
        groups[mask.bit_length()-1].append((mask,coefficient))
    character = 0
    for j,group in sorted(groups.items()):
        total = sum(c*(1-2*((character&mask).bit_count()%2)) for mask,c in group)
        if total>0:
            character |= 1<<j
    answer = {v:sign^((character&directions[v]).bit_count()%2) for v,sign in values.items()}
    if 4*ordinary_loss(clauses,answer)>wrong:
        raise ArithmeticError("conditional rounding exceeded its starting expectation")
    return answer


def construct(clauses,widths,table):
    """Derandomize a product sign table. Each site is (tuple of local directions, scalar sign)."""
    widths = tuple(widths)
    if not widths or any(width not in (1,2,3) for width in widths):
        raise ValueError("need small nonempty Pauli factors")
    phases = {site:bit for site,(_,bit) in table.items()}
    if any(len(digits)!=len(widths) or bit not in (0,1)
           or any(not 0<=a<4**w for a,w in zip(digits,widths)) for digits,bit in table.values()):
        raise ValueError("invalid signed local digits")
    directions = {}
    for site,(digits,_) in table.items():
        packed = 0
        for a,w in zip(digits,widths):
            packed = (packed<<(2*w)) | a
        directions[site] = packed

    patterns = Counter()
    for row in clauses:
        if len(row)!=3 or len(set(map(abs,row)))!=3:
            raise ValueError("expected three distinct named literals")
        a,b,c = (abs(v) for v in row)
        local = tuple(zip(table[a][0],table[b][0],table[c][0],widths))
        if any(x^y!=s for x,y,s,_ in local):
            raise ValueError("a full raw parity has the wrong direction")
        target = 1^(sum((v<0)^phases[abs(v)] for v in row)%2)
        phase = sum(multiply(x,y,w) for x,y,_,w in local)%4
        if phase!=2*target:
            raise ValueError("the signed raw product is incorrect")
        masks = tuple(line_mask(x,y) for x,y,_,_ in local)
        patterns[masks] += 1-2*target

    # Keep a joint signed coefficient for every tuple of remaining local line masks.
    mass = dict(patterns)
    starting_bias = sum(c*mean_product(widths,masks) for masks,c in mass.items())
    chosen = []
    for i,width in enumerate(widths):
        objectives = Counter()
        for masks,c in mass.items():
            objectives[masks[0]] += c*mean_product(widths[i+1:],masks[1:])
        def objective(word):
            return sum(c*(1-2*((mask&word).bit_count()%2)) for mask,c in objectives.items())
        word = max(local_sign_tables(width),key=objective)
        chosen.append(word)
        reduced = Counter()
        for masks,c in mass.items():
            reduced[masks[1:]] += c*(1-2*((masks[0]&word).bit_count()%2))
        mass = reduced

    values = {site:phase^(sum((w>>a)&1 for w,a in zip(chosen,digits))%2)
              for site,(digits,phase) in table.items()}
    answer = minimize_wrong_corners(clauses,values,directions)
    if 8*ordinary_loss(clauses,answer)>len(clauses)-starting_bias:
        raise ArithmeticError("the final score exceeds the certified product price")
    return answer,(len(clauses)-starting_bias)/8


@lru_cache(maxsize=16384)
def mean_product(widths,masks):
    value = Fraction(1)
    for width,mask in zip(widths,masks):
        value *= local_mean(width,mask)
    return value
