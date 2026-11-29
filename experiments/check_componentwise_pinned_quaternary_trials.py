"""Compare independently enumerated digit fibers with pinned component tree trials."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import ceil, prod
from random import Random

from check_sampling_closed_quaternary_additions import cycle_matching, make_rows
from check_sat_loss_at_five_row_junctions import literal_masks, loss, print_native
from componentwise_pinned_quaternary_trials import PinnedQuaternaryTrials
from learning_quaternary_witness_codes import _native_lift
from recovering_quaternary_addition_from_signed_packets import signed_packet
from reducing_all_closed_quaternary_additions import AllClosedQuaternaryLaw


DIGITS = range(4)


def edge_digit(word, names):
    low, high = names
    return (word >> (low-1) & 1) + 2*(word >> (high-1) & 1)


def necklace(m, rng):
    edges = []
    for i in range(m):
        edges.extend((4*i+u,4*i+v) for u,v in combinations(range(4),2) if (u,v) != (0,1))
    ports = tuple(range(len(edges),len(edges)+m))
    edges.extend((4*i+1,4*((i+1)%m)) for i in range(m))
    regs = [(2*i+1,2*i+2) for i in range(len(edges))]
    last = 2*len(regs)
    rows = []
    for v in range(4*m):
        inc = [i for i,e in enumerate(edges) if v in e]
        rng.shuffle(inc)
        # The local equation uses a minus sign on the output. Sending -x at
        # that port makes every received digit contribute +x, at both ends.
        frames = (tuple(DIGITS),tuple(DIGITS),(0,3,2,1))
        (_, block), last = signed_packet(regs,inc,frames,last)
        rows.extend(block)
    # Recover the connectors strictly by their original pair of named bits.
    mapping = list(range(1,last+1))
    rng.shuffle(mapping)
    marks = [tuple(mapping[n-1] for n in regs[e]) for e in ports]
    shuffled = [tuple((1 if x>0 else -1)*mapping[abs(x)-1] for x in rng.sample(row,3))
                for row in rows]
    rng.shuffle(shuffled)
    return shuffled,last,marks


def indexed_pins(law, named_pairs, digits):
    locate = {frozenset(pair):i for i,pair in enumerate(law.registers)}
    pins = {}
    for pair,d in zip(named_pairs,digits,strict=True):
        bits = {name:(d>>j)&1 for j,name in enumerate(pair)}
        i = locate.get(frozenset(pair))
        if i is None:
            # An equally valid recovered digit can use a local XOR alias in
            # place of one original register bit. Read its sign from the rows.
            candidates = [k for k,reg in enumerate(law.registers) if set(reg) & bits.keys()]
            i, = candidates
            alias, = set(law.registers[i])-bits.keys()
            scope = set(pair) | {alias}
            corners = {tuple(int(-n in row) for n in sorted(scope)) for row in law.rows
                       if {abs(a) for a in row} == scope}
            forbidden, = {sum(c)%2 for c in corners}
            assert len(corners) == 4
            bits[alias] = 1 ^ forbidden ^ (sum(bits.values())%2)
        pins[i] = sum(bits[name]<<j for j,name in enumerate(law.registers[i]))
    return pins


def diamond_table():
    count = Counter()
    for a,b,c,d,e in product(DIGITS,repeat=5):
        # Internal edges 02,03,12,13,23; each external edge is at 0 or 1.
        if (a+c+e)%4 == 0 and (b+d+e)%4 == 0:
            count[(-a-b)%4,(-c-d)%4] += 1
    assert all(count[left,right] == 8*int(left%2 == right%2) for left,right in product(DIGITS,repeat=2))
    return count


def accepted_seeds(component):
    out = []
    for ds in product(DIGITS,repeat=len(component.chords)):
        values = component.tree_trial(ds)
        if values is not None:
            out.append(values)
    keys = set(tuple(sorted(w.items())) for w in out)
    assert len(keys) == len(out)
    return out


def native_check(rows, word):
    scored = 0
    old_names = max(abs(v) for row in rows for v in row)
    used_word = word & ((1 << old_names)-1)
    assert not loss(literal_masks(rows),used_word)
    for decorated in (False,True):
        anchor,_,blocks = print_native(rows,decorated)
        masks = literal_masks(row for block in blocks for row in block)
        for root in (0,1):
            full = _native_lift(blocks,rows,used_word,anchor,root,decorated)
            assert not loss(masks,full)
            scored += len(masks)
    return scored


class DigitTape:
    def __init__(self,digits):
        self.digits = iter(digits)

    def randrange(self,bound):
        assert bound == 4
        return next(self.digits)


def count_transcript(engine):
    """Force known waiting times and independently price the median of nine products."""
    eps = Fraction(1,2)
    components = engine.components
    hits = 2 + ceil(8*len(components)/eps**2)
    named_seeds = 2**len(engine.source.law.padding) * prod(4**len(c.chords) for c in components)
    tape = []
    products = []
    for batch in range(9):
        estimate = Fraction(named_seeds)
        for j,c in enumerate(components):
            seeds = list(product(DIGITS,repeat=len(c.chords)))
            rejected = next(s for s in seeds if c.tree_trial(s) is None)
            accepted = next(s for s in seeds if c.tree_trial(s) is not None)
            misses = (7*batch+3*j)%11
            tape.extend(rejected*misses)
            tape.extend(accepted*hits)
            estimate *= Fraction(hits-1,hits+misses-1)
        products.append(estimate)
    rng = DigitTape(tape)
    assert engine.relative_named_count(eps,1,rng=rng) == sorted(products)[4]
    assert next(rng.digits,None) is None
    return len(tape)


def necklaces():
    rng = Random(575)
    cells = diamond_table()
    stats = Counter()
    for m in (1,2,3,8,32):
        rows, maximum, marks = necklace(m,rng)
        law = AllClosedQuaternaryLaw(rows,names=maximum+7)
        unpinned = PinnedQuaternaryTrials(law,{})
        assert len(unpinned.components) == 1 and unpinned.nonempty and len(law.law.padding) == 7
        allowed = tuple(2*(i%2)+m%2 for i in range(m))
        pins = indexed_pins(law.law,marks,allowed)
        engine = PinnedQuaternaryTrials(law,pins)
        assert engine.nonempty and len(engine.components) == m
        assert all(len(c.vertices)==4 and len(c.chords)==2 for c in engine.components)
        choices = [accepted_seeds(c) for c in engine.components]
        assert all(len(a)==8 for a in choices)
        stats['local chord seeds'] += 16*m
        global_seed_count = 4**len(law.law.chords)
        assert Fraction(8**m,global_seed_count) == Fraction(1,2**(m+2))
        if m <= 3:
            # Partition the original global chord seed space by the named
            # connector values. Check the full support, including all impossible pins.
            exact = Counter()
            for values in accepted_seeds(unpinned.components[0]):
                word = law.law.named_word(values)
                assert not loss(literal_masks(rows),word)
                exact[tuple(edge_digit(word,pair) for pair in marks)] += 1
                stats['global witness row checks'] += len(rows)
            assert sum(exact.values()) == 2*16**m
            for ds in product(DIGITS,repeat=m):
                expected = prod(cells[ds[i-1],ds[i]] for i in range(m))
                assert exact[ds] == expected
                assert PinnedQuaternaryTrials(law,indexed_pins(law.law,marks,ds)).nonempty == bool(expected)
                stats['complete connector vectors'] += 1
            for t in range(1,m+1):
                for subset in combinations(range(m),t):
                    ds = tuple(allowed[j] for j in subset)
                    partial = indexed_pins(law.law,[marks[j] for j in subset],ds)
                    residual = PinnedQuaternaryTrials(law,partial)
                    assert len(residual.components) == t
                    nsolutions = 1
                    for c in residual.components:
                        good = len(accepted_seeds(c))
                        assert good*2 == 4**len(c.chords)
                        nsolutions *= good
                    assert nsolutions == 8**m * 2**(m-t)
                    stats['partial-cut factorizations'] += 1
            assert global_seed_count == 4*16**m
            stats['global chord seeds'] += global_seed_count

        seen_padding = set()
        for _ in range(16):
            word = engine.draw(rng)
            assert not loss(literal_masks(rows),word)
            assert tuple(edge_digit(word,pair) for pair in marks) == allowed
            seen_padding.add(word >> maximum)
            stats['conditioned named witnesses'] += 1
        assert len(seen_padding)>1
        if m == 2:
            stats['bare/decorated lifted rows'] += native_check(rows,word)
            estimated = engine.relative_named_count(Fraction(1,2),4,rng=rng)
            target = 8**m * (1 << len(law.law.padding))
            assert Fraction(target,2) <= estimated <= Fraction(3*target,2)
            stats['seeded approximate counts'] += 1
            stats['scripted count digits'] += count_transcript(engine)
        if m>1:
            bad = (allowed[0]^1,) + allowed[1:]
            impossible = PinnedQuaternaryTrials(law,indexed_pins(law.law,marks,bad))
            assert not impossible.nonempty and impossible.relative_named_count(Fraction(1,2),2,rng=rng)==0
            try:
                impossible.draw(rng)
            except ValueError:
                pass
            else:
                raise AssertionError('inconsistent pins yielded a word')
    return stats


def local_literal_tables(law):
    # Direct summation on each printed packet. The helpers are private and
    # their unique values determine the entire named word from the registers.
    tables = []
    used = set()
    for packet in law.tables:
        bits = [name for e in packet.ports for name in law.registers[e]]
        helpers = sorted({abs(a) for row in packet.rows for a in row}-set(bits))
        assert not used.intersection(helpers)
        used.update(helpers)
        names = bits+helpers
        renumber = {name:i+1 for i,name in enumerate(names)}
        masks = literal_masks(tuple((1 if a>0 else -1)*renumber[abs(a)] for a in row) for row in packet.rows)
        fills = {}
        for word in range(1 << len(names)):
            if not loss(masks,word):
                digits = tuple((word >> (2*j)) & 3 for j in range(3))
                assert digits not in fills
                fills[digits] = sum(((word >> (6+i))&1) << (name-1) for i,name in enumerate(helpers))
        assert len(fills)==16
        tables.append((packet.ports,fills))
    return tables


def component_laws():
    rng = Random(1652)
    stats = Counter()
    for sample in range(6):
        edges = cycle_matching(4)
        rows = make_rows(edges,{i for i in range(6) if (sample >> (i%3))&1},rng,general=True)
        maximum = max(abs(x) for row in rows for x in row)
        cert = AllClosedQuaternaryLaw(rows,names=maximum+3)
        law = cert.law
        local = local_literal_tables(law)
        keys = tuple(range(6))
        actual = {}
        for ds in product(DIGITS,repeat=6):
            fillings = [f.get(tuple(ds[e] for e in ports)) for ports,f in local]
            if None in fillings:
                continue
            word = sum(((ds[e]>>j)&1) << (name-1) for e in keys for j,name in enumerate(law.registers[e]))
            word |= sum(fillings)
            assert not loss(literal_masks(rows),word)
            actual[ds] = word
        stats['global received digit tuples'] += 4**6
        for subset in range(1 << 6):
            selected = [i for i in keys if subset>>i&1]
            trial = {e:rng.randrange(4) for e in selected}
            examples = [trial]
            if actual:
                ref = rng.choice(list(actual))
                examples.append({e:ref[e] for e in selected})
            for pins in examples:
                engine = PinnedQuaternaryTrials(cert,pins)
                expected = {ds for ds in actual if all(ds[e]==v for e,v in pins.items())}
                assert engine.nonempty == bool(expected)
                banks = [accepted_seeds(c) for c in engine.components]
                observed = set()
                for pieces in product(*banks):
                    values = dict(pins)
                    for part in pieces:
                        assert values.keys().isdisjoint(part)
                        values.update(part)
                    ds = tuple(values[i] for i in keys)
                    assert ds not in observed
                    observed.add(ds)
                assert observed == expected
                stats['exact pinned support checks'] += 1
                if expected:
                    word = engine.draw(rng)
                    ds = tuple(edge_digit(word,pair) for pair in law.registers)
                    assert ds in expected and word & ((1 << maximum)-1) == actual[ds]
                    if len(selected)==6:
                        # Every vertex is isolated; completion consists only of its fixed digits.
                        assert len(engine.components)==4 and all(not c.chords for c in engine.components)
                        estimate = engine.relative_named_count(Fraction(1,4),2,rng=rng)
                        assert estimate==8
                        stats['exact deterministic counts with padding'] += 1
    return stats


if __name__ == '__main__':
    print('Diamond necklace:', dict(necklaces()), flush=True)
    print('Signed-frame controls:', dict(component_laws()), flush=True)
